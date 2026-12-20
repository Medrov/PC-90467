# Exact standing-wave transparency for every refractive index above 2K/√3

**Islam Mederov (Ислам Медеров) · Independent Researcher · [@Medrov](https://github.com/Medrov)**

For the Fourier moment in PC-90467 the certificate at $T=3/4$ gives an admissible body at **every** $n>K/\sqrt{3/4}$, hence in particular at $5.188543$. This is an upper bound on the infimum. The original construction is due to Xinglang Zhang and Zhiqing Cui. The enlargement of its convergence interval here uses a weighted bound for the field of a finite shape prefix, separate trace inequalities for the change caused by higher shape orders, and a direct computation of the first twelve coefficients of the velocity multiplier.

For this certificate, Sections 1–3 give the analytic construction and finite inputs. Section 4 supplies the induction, with its optional two-group estimate omitted. Section 5 derives the weighted replacement of the budget test. Its final three subsections specify how to combine the refinements and which constants to use. Section 6 proves admissibility.

## Scope and dependencies

This note checks which parts of [Zhang and Cui's standing-wave construction](https://github.com/DelicateNorman/standing-wave-existence/tree/46fb8101b53e1afd334449a278a943021c31a802) survive a change of truncation order and interval. It uses their notation and proof strategy. The [problem](https://github.com/OpenRSI-Foundation/physics-commons/issues/3677) defines transparency by the vanishing Fourier integral. No separate identification of electromagnetic transmission boundary data is needed.

Write $K$ for the first strictly positive zero of $\sin K-K\cos K$ and $Q=K^2$. The derivative $x\sin x$ shows that this zero is unique on $(\pi,3\pi/2)$ and is the first positive one. The endpoint sign checks in [prefix.py](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/prefix.py) give $20<Q<20.2$. The normalized log radius is $h(t,\omega)$, the physical radius is $\sqrt{t}\exp h(t,\omega)$, and $t=Q/n^2$. A successful estimate at $T$ will give a body for **each** $n>K/\sqrt T$. A strict inequality $Q<T n_0^2$ suffices to include $n_0$.

The original proof uses a degree-$N$ Taylor polynomial for $h$, a degree-$J$ Taylor polynomial for an auxiliary field on the ball, and a positive scalar budget $b$. The choice $(N,J,T,b)=(34,5,0.416,0.00025)$ is replaceable. The conditions below suffice for the original comparison. In the new certificate the global unweighted test fails. Section 5 gives an alternative weighted comparison and specifies the corresponding changes to the sufficient conditions.

1. Compute upper bounds on the indicated angular norms through degree $N$ and the five auxiliary field norms through degree $J$. Their coefficient arrays must dominate coefficient by coefficient. Require $0\le J<N$.
2. Use the radial inequalities and a nonnegative coefficientwise velocity majorant $\mathcal V$ as derived below. When using the original high-degree split, require $\sqrt{(8+2J)(9+2J)}\le 2(N+1)+1/2$. This holds for $N\ge J+4$.
3. At the endpoint require the operator bound $R(T)<1$, $\sqrt T\,\exp H(T)<\pi/2$, and $q(T)<1$, with $R,H,q$ defined below. The published implementation also checks $T\exp(2H(T))<2$, a sufficient condition for the second inequality.
4. For some $b>0$, require $T([\ge N]\mathcal V)(T)\le b$, using the same budget in all padding terms. Here $[\ge N]$ retains the terms of time degree at least $N$. Strictness provides useful numerical slack.

The smaller thresholds $H<0.05$, $d<0.11$, $q<0.28$ and tail $<0.000240$ in the original numerical table describe one certificate. Their geometric and analytic uses follow from the conditions above. The original implementation of the field calculation has its own restriction $J\le5$, explained below.

## 1. Formal motion and exact moments

Use scaled polar coordinates $r,\omega$, with $\mu=\omega_3$, $f_t=\cos(\sqrt t\,r\mu)$ understood by its entire series in $t$, and $D=r\partial_r$. The moving boundary is $r=\exp h$, starting at the unit sphere. Solve formally
$$
(\Delta+Q)g=\partial_t f_t,\qquad g(e^h\omega)=0.
$$
The derivative on the right is at a fixed point. A particular solution is $\partial_t(f_t/(Q-t))$. At order $m$, cancel its boundary discrepancy, including earlier corrections composed with the moving radius, using regular homogeneous waves $U_l(r)P_l(\mu)$ with $U_l(1)=1$. These exist for every needed even $l$ by the radial estimates below. The angular degree through time order $m$ in $g$ is at most $2m+2$.

Put $W(r,\omega)=g(re^h,\omega)$ and $Z=\nabla_S h\cdot\nabla_S h$. Use the bilinear product for complex Taylor variables. At the moving boundary the normal speed and the field derivative, for a real formal parameter, are
$$
V_\nu=\frac{e^h\partial_t h}{\sqrt{1+Z}},\qquad
\partial_\nu g=\sqrt{1+Z}\,e^{-h} DW(1).
$$
The second formula follows because the tangential derivative of the zero Dirichlet trace vanishes. The choice
$$
\partial_t h=-(1+Z)e^{-2h}\sec(\sqrt t\, e^h\mu)\,DW(1)
$$
therefore enforces $f_t V_\nu=-\partial_\nu g$. Only $h_1,\ldots,h_m$ enter the right side at order $m$, giving $h_{m+1}$ after division by $m+1$. The product rule for the spherical Laplacian shows by induction that $\deg h_m\le 2m$ and $\deg W_m\le2m+2$. Real, even, zonal coefficients are preserved.

For any entire test $(\Delta+Q)v=0$, the transport formula and Green's second identity now give zero derivative of $\int_{r<e^h}f_tv$. For clarity, truncate $h$ at degree $m+1$ and $g$ at degree $m$ and perform the calculation on the resulting ordinary real domains for small real $t$. The omitted trace $g|_{\partial D}$ and its angular derivatives are $O(t^{m+1})$ uniformly, so the discarded boundary terms have this same order. This proves the formal identity at every order, without using a convergent expansion for $g$. For $v=e^{-iK\theta\cdot x}$ the constant moment is $4\pi(\sin K-K\cos K)/K^3=0$.

The same argument for $v=U_lP_l$ gives a triangular computation of the shape, since integrating $r^{2j+2}U_l(r)$ from $1$ to $e^h$ introduces $h_m$ with coefficient one at $j=0$ and time order $m$. The initial moment vanishes by orthogonality for $l>0$ and by the ball identity for $l=0$. Thus the shape computed by this independent moment recursion is the one generated by the velocity. For a finite prefix, all integrations reduce to the recurrence in [prefix.tex](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/prefix.tex). In particular $s_0=0$ follows from $j_1(K)=0$, $j_2(K)=-j_0(K)\ne0$, and $j_3(K)=5j_2(K)/K$. The radial contraction for $l\ge4$ works at odd degrees too, so no additional odd Bessel zero occurs in the ratio recurrence. At high order the recurrence is ill-conditioned and numerical enclosures must remain finite.

## 2. Operators on the fixed ball

With $L_l=l(l+1)$ and $\lambda_l=\sqrt{L_l}$, define $|u|_0,|u|_1,|u|_2,|u|_c$ as sums of absolute Legendre coefficients with weights $1,\lambda_l,L_l,\max(2,\lambda_l)$. For radial functions take the supremum of each angular coefficient over radius before summation. All series inequalities here compare every coefficient separately.

For the product $P_iP_l=\sum_j p_j P_j$, the coefficients form a probability law supported on $|i-l|\le j\le i+l$. Positivity follows by applying the spherical harmonic addition theorem to the tensor product of its two positive kernels. Orthogonality gives the lower triangle inequality, and evaluation at one gives unit mass. Differentiating once and twice at one gives
$$
\mathbb E L_j=L_i+L_l,\qquad \operatorname{Var} L_j=2L_iL_l.
$$
In particular the commutator multiplier for $[\Delta_S,P_i]P_l$ has mean absolute value at most $\sqrt{L_i^2+2L_iL_l}$. For $i>0$ even this is at most $L_i\sqrt{1+L_l/3}$, and for $i=0$ the commutator vanishes. For the gradient product the multiplier is $(L_i+L_l-L_j)/2$, hence the norm bound $\lambda_i\lambda_l/\sqrt2$. Subadditivity of $\lambda$ on the angular support gives $|ab|_c\le |a|_0|b|_c+|a|_1|b|_0$. Consequently $|Z|_0\le |h|_1^2/\sqrt2$ and $|Z|_1\le\sqrt2 |h|_1|h|_2$.

Let $\mathcal L^{-1}$ solve $(D^2+D+\Delta_S+Qr^2)W=rF$ with bounded behavior at zero and zero boundary value. Pulling back the physical equation replaces each angular derivative at fixed physical radius by its derivative minus the corresponding derivative of $h$ times $D$. This gives
$$
W=\mathcal L^{-1}(S+\mathcal B_h W),\quad
S=-\tfrac12 r^3e^{4h}\mu^2\operatorname{sinc}(\sqrt t\, r e^h\mu),
$$
$$
\mathcal B_h W=[\Delta_S,h]DW/r-ZD^2W/r-(e^{2h}-1)QrW.
$$
The zero-order term of each physical field at the origin is a constant in angle. All higher radial powers start at $r^2$ by parity. Thus the apparent divisions by $r$ in the equation are harmless for the composed formal coefficients. The change of variables is needed only for $0<r\le1$.

For a single mode $l$ of a unit-bounded input the five output norms are
$$
\sqrt{1+L_l/3}\|W_l'\|_\infty,\quad
\|D^2W_l/r\|_\infty,\quad \|QrW_l\|_\infty,\quad
|W_l'(1)|,\quad \max(2,\lambda_l)|W_l'(1)|.
$$
The bounds in the pinned source are $(1.38,3.14,2.62,0.64,1.37)$ on all even modes and $(0.71,2.35,0.18,0.12,1)$ for $l\ge8$. The radial constants depend on $Q$ alone.

* For $l\ge4$ the nonpositive Laplace Green kernel implies $|W_l|\le r(1-r^{l-1})/(L_l-2)$ before adding the potential. Maximizing $20.2r^2(1-r^{l-1})/(L_l-2)$ gives the contraction $\beta_l$ of [radial.tex](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/radial.tex). Taking absolute derivatives on both sides of the diagonal yields $d_l=(2L_l-1)/((2l+1)(L_l-2))$ for the derivative and $1/(l+2)$ for its boundary value. The effective input grows by at most $1/(1-\beta_l)$. For $l\ge16$, $\beta_l<0.075$ and $\beta_l\le1.5/(l+2)$ since $L_l-2=(l-1)(l+2)$. The latter, with $\lambda_l\le l+1/2$, is necessary for the uniform last-column bound one. The elementary bounds $d_l\le1.02/l$, $\sqrt{1+L_l/3}\le0.6l$ give the remaining columns. The finite even modes $4,\ldots,14$ use direct interval comparisons.
* For $l=0,2$ the [Green kernel construction](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/green.tex) uses regular and singular Frobenius modes and their Wronskian. The radial integral splits at the evaluation point. For the second Euler derivative the diagonal jump contributes exactly the input after division by $r$. At $l=0$ the regular $D^j$ factors for $j=1,2$ start at $r^2$, cancelling the inverse power of $r$ in the right integral. The auxiliary integrals on each cell obey the source recurrences by direct integration of constant upper bounds for the polynomial factors. Each propagated estimate interpolates monotonically between its endpoint values. This justifies using the larger endpoint bound throughout the cell. The Frobenius remainder after index 32 is bounded by the geometric estimate in the source, also for the divided derivatives. The checker adds a symmetric error of radius $2^{-60}$ on each cell and encloses the boundary normalization separately. It also checks that the normalization denominator excludes zero.

## 3. Enclosing a polynomial of fields

Let $W^p=[\le J]W$. Denote by $U,V,B_f,A_0,A_c$ the five polynomial bounds formed by summing the quantities in Section 2 for each coefficient $W_j$, $j\le J$. Retain the individual bounds $a_{jl}\ge\|W'_{j,2l}\|_\infty$ as well. In these subscripts $l$ denotes half the angular degree.

In the physical particular solution the order $m$ term is
$$
(m+1)\sum_{j=0}^{m+1}\frac{(-1)^j r^{2j}\mu^{2j}}{Q^{m-j+2}(2j)!}.
$$
Each power $r^k$ acquires a multiplier $e^{kh}$ after composing with the dilation. Its order-$m$ multiplier $E_m$ satisfies $mE_m=k\sum_{d=1}^m d h_d E_{m-d}$, $E_0=1$. At each time order project the boundary error onto each degree $l$ and subtract that projection times the normalized regular mode. This enforces the trace condition by triangularity. A radial grid of interval cells whose union contains $[0,1]$ encloses the suprema of the resulting polynomials. Any positive cell count works, with a possible loss of tightness.

Here is a general cutoff test for [field.py](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/field.py). Retain radial powers $k<M_r$ for an even $M_r>2J+2$. Suppose the interval checks establish $\sum_{j=1}^{J+1}|h_j|_0<1$ and physical amplitudes below $1000$ in the basis whose first radial coefficient equals one. These checks can be made successively, including the boundary numerator error from earlier orders and the denominator error before each division. The Frobenius recursion gives a coefficient bound $6^s/(s!)^2$ at $k=2s+l$. All omitted indices have $s\ge s_*=M_r/2-J-1$ and $k\le2s+2J+2$. The angular norm of each required multiplier is at most $3k^J$ by summing the finite exponential expansion. Each radial operator costs at most $21k^2$ since $Q<21$ and all powers remaining after division by $r$ are nonnegative. Provided
$$
\frac6{(s_*+1)^2}\left(1+\frac2{M_r}\right)^{J+2}\le\frac12,
$$
the successive terms of this upper sum decrease at least geometrically. A common absolute error for the boundary numerator, denominator and each final radial bound is
$$
\epsilon_*=
21\cdot 3\cdot 1000\cdot(J+1)(J+2)\cdot 2
\frac{6^{s_*}M_r^{J+2}}{(s_*!)^2}.
$$
There are at most $J+1$ time orders and $J+2$ angular modes per order. Projection costs at most one by the angular product bound. No power of the particular solution is omitted. For $(J,M_r)=(5,80)$ the bound is below $2^{-101}$. For $(14,150)$ it is below $2^{-248}$ and for $(22,190)$ it is below $2^{-295}$. These comparisons reduce to integer multiplication. Any larger absolute radius in the interval operations is safe if all other enclosures succeed.

## 4. Scalar comparison and finite induction

Use scalar majorants $H,d,q$ for $|h|_0,|h|_1,|h|_2$ with zero constant terms. Write
$$
e=\exp(2H),\quad z=d^2/\sqrt2,\quad x=\sqrt{t e},\quad
S_*=\tfrac12 e^2\sinh(x)/x,\quad
R=1.38q+3.14z+2.62(e-1).
$$
All appearances of $x$ use even series in $x$. The sinc expansion gives $|S|_0\le S_*$ since $|\mu^{2j}|_0=1$. The angular estimates and radial bounds give $\|\mathcal B_h\mathcal L^{-1}\|_{0\to0}\le R$ coefficientwise. The positive time order of this operator makes the formal inverse by a geometric series well defined. In particular $W-W^p=\mathcal L^{-1}F$ where
$$
F=[>J](S+\mathcal B_h W^p)+\mathcal B_h\mathcal L^{-1}F,\qquad
|F|_0\le E=\frac{[>J](S_*+qU+zV+(e-1)B_f)}{1-R}.
$$
The trace bounds are $T_c=A_c+1.37E$ and $T_0=A_0+0.64E$.

The velocity multiplier $(1+Z)e^{-2h}\sec(\sqrt t\, e^h\mu)$ has norm-zero and norm-one bounds
$$
C=e\sec x(1+z),\qquad
A=e\sec x\left((1+z)\eta+\sqrt2\, d q\right),\qquad
\eta=2d+(1+d)x\tan x .
$$
Indeed, the secant and tangent series have nonnegative coefficients by their differential identities. For the $2j$ power use $|\mu^{2j}|_1\le 2\sqrt j\le 2j$ by the mean formula in Section 2 applied successively, and $|e^{2jh}|_1\le 2j d e^j$. The factor $2j$ acts on the secant series as $x\partial_x$. The angular product rule then gives the unsplit velocity majorant
$$
\mathcal V=C T_c + A T_0.
$$
All scalar functions just constructed have nonnegative series in the majorizing inputs. In particular the majorants for the source, velocity multiplier and perturbation operator also bound differences by differences. To see this, substitute $h=h^0+u$ before expanding multilinearly. Subtraction of the expression at $h^0$ retains just terms with at least one $u$. Applying the corresponding norm estimates to each factor separately bounds that sum by the full majorant minus its value at the prefix, provided the full input bounds are the sums of prefix and increment bounds. This observation will be used in Section 5.

Write $h^0=[\le N]h$ and let $H^p,d^p,q^p$ be coefficientwise polynomial bounds on its three norms. For $M\ge N$ define
$$
L_M=\sum_{N<m\le M}m|h_m|_cT^m.
$$
The induction starts at zero. Suppose $L_M\le b$ and take $u=[\le M]h-h^0$. Use a nonnegative polynomial $Y$ with coefficients $m|h_m|_c$ on $N<m\le M$, placing the unused budget at $M+1$ so $Y(T)=b$. Then
$$
H=H^p+\frac{Y}{2(N+1)},\qquad
d=d^p+\frac{Y}{N+1},\qquad
q=q^p+\alpha Y,\qquad \alpha=2+\frac1{2(N+1)}.
$$
These bounds follow from $\deg h_m\le 2m$ and $\lambda_l\le l+1/2$. Evaluating the formal field and velocity on the polynomial $h^0+u$ gives the true velocity through order $M$ by causality. Thus
$$
L_{M+1}\le T([\ge N]\mathcal V)(T).
$$
For the original unweighted test the full majorants converge at the endpoint by $R(T)<1$ and $\sqrt T\,\exp H(T)<\pi/2$. Every coefficient removed in $[>J]$ or $[\ge N]$ depends only on the prefix, and full endpoint values depend only on $Y(T)$. Compute the removed terms modulo $t^N$, using exactly the same numerical upper coefficients as in the endpoint evaluation. This justifies subtracting the finite polynomial, with both terms enclosed by interval arithmetic. The same induction works with either refinement below.

### Original two-group estimate

For the optional split of [majorant.tex](https://github.com/DelicateNorman/standing-wave-existence/blob/46fb8101b53e1afd334449a278a943021c31a802/majorant.tex), put
$$
\delta=Y\sum_{j=0}^J U_j t^j\left(\alpha-\frac{\lambda_{8+2j}}{N+1}\right).
$$
Assume these coefficients are nonnegative. In the commutator on $W_j$ an output below angular degree eight requires the shape degree to be at most $8+2j$ by parity and the triangle rule. The low-output estimate can therefore use $\lambda_{8+2j}Y/(N+1)$ in place of $\alpha Y$ in that term. This reduces the first forcing majorant by $\delta$ on projection to degrees below eight. The unrestricted estimate remains unchanged. If $R_8=0.71q+2.35z+0.18(e-1)$, applying $R_8$ to the total and the extra $R-R_8$ to the low part saves $(R-R_8)\delta$ on the first perturbation. All further perturbations use $R$. Hence replace $E$ by $E-(R-R_8)\delta/(1-R)$ in the traces and subtract $0.37\delta$ from $T_c$ and $0.52\delta$ from $T_0$ for the immediate trace. These expressions still majorize coefficientwise. No lower bound on the actual high modes was assumed.

## 5. A refinement by angular support

Separate two velocities. The first is evaluated at $h^0$ alone. The second is the difference incurred by adding $u$. The first can be bounded entirely by scalar series at the prefix, including the subtraction of the known low orders. For the second we can work with an endpoint sum of norms and retain the angular degree information through repeated applications of the field perturbation.

### Trace estimate for a forcing of known support

For the rest of this section plain scalar values denote evaluations at $T$ unless a coefficient is requested. Superscript $p$ on a majorant means the value obtained from the prefix $H^p,d^p,q^p$ alone. Let $\gamma=A/C\ge0$. For any series $G$ define $\|G\|_{s,T}=\sum_m T^m|G_m|_s$. Consider the map
$$
\mathscr D_h F
= D\mathcal L^{-1}\sum_{a=0}^\infty
(\mathcal B_h\mathcal L^{-1})^a F\bigg|_{r=1}.
$$
We seek a bound $w_i$ on $\|\mathscr D_h F\|_{c,T}+\gamma\|\mathscr D_h F\|_{0,T}$ per unit of $\|F\|_{0,T}$ for arbitrary forcing supported in angular degrees at least $2i$.

The following support-only recursion is an intermediate bound. The numerical certificate replaces this recursion with the finite trace inequalities below. Fix an integer $B\le N+1$ and define radial bounds $(u_i,v_i,f_i,x_i,y_i)$ for the five quantities of Section 2 on **all** even degrees at least $2i$, $0\le i\le B$. For example, form successive componentwise maxima starting from a rigorous row for degrees at least $2B$. At $l=2i\ge4$ use the row
$$
\left(
\frac{\sqrt{1+L_l/3}\,d_l}{1-\beta_l},
1+\frac{d_l+L_l/(L_l-2)}{1-\beta_l},
\frac{\beta_l}{1-\beta_l},
\frac1{(l+2)(1-\beta_l)},
\frac{\lambda_l}{(l+2)(1-\beta_l)}
\right).
$$
For $B\ge20$ a sufficient terminal row is
$$
(0.65,\,2.16,\,0.083,\,1/((2B+2)0.925),\,1).
$$
Indeed $l\ge40$ gives $\beta_l\le20.2/1638<0.013$. Combining this with the elementary bounds in Section 2 proves the first four entries and $\beta_l\le1.5/(l+2)$ proves the fifth.

Put $\sigma_i=u_iq+v_i z+f_i(e-1)$ as a series, and $\sigma_{ik}=T^k[t^k]\sigma_i$. Suppose $\sigma_0(T)<1$. Set
$$
w_0=\frac{y_0+\gamma x_0}{1-\sigma_0(T)},\qquad
w_i=y_i+\gamma x_i+w_0\sigma_i(T)
+\sum_{1\le k<i}\sigma_{ik}(w_{i-k}-w_0).
$$
To prove the bound, first truncate the Neumann expansion at any finite number of perturbations. The trace with no perturbation costs at most $y_i+\gamma x_i$. The order-$k$ term of one perturbation maps the supported forcing to degrees at least $2\max(0,i-k)$, since each factor at time order $k$ has angular bandwidth at most $2k$. This also holds for the gradient and commutator products by the triangle rule. Its norm costs at most $\sigma_{ik}$. Charging the remaining steps by induction costs at most $\sigma_{ik}w_{\max(0,i-k)}$. Summing those positive terms gives precisely the displayed recursion. Only $k<i$ require coefficient extraction, hence they are unaffected by $Y$. Each $w_i$ is valid on its entire specified support, even if some numerical upper bounds do not decrease. Let the truncation increase to infinity. The formal coefficients stabilize, and Fatou's inequality gives the desired bound. Equivalently, the same proof bounds the series of absolute contributions.

### Velocity difference

Let $W^0$ be the full formal field computed with $h^0$. It agrees through order $J$ with $W^p$. In the difference of the two field equations, move the term $\mathcal B_h(W-W^0)$ to the left, taking $h=h^0+u$. The trace difference is therefore $\mathscr D_h\Delta$ with
$$
\Delta=S(h)-S(h^0)+(\mathcal B_h-\mathcal B_{h^0})W^0 .
$$
Except for the single term $[\Delta_S,u]DW^p/r$, the norm of this forcing is bounded by
$$
O=S_*-S_*^p+(z-z^p)V+(e-e^p)B_f+(R-R^p)E^p .
$$
Here $E^p$ bounds the residual forcing for $W^0-W^p$. The last factor $R-R^p$ uses the unweighted difference estimate from Section 4 with the global radial row.

The exceptional term has weighted trace cost bounded by
$$
P=b\max_{1\le k\le K_*}
\frac{1}{\max(N+1,k)}
\sum_{j=0}^J T^j\sum_{l=0}^{j+1}
a_{jl}\sqrt{L_{2k}+2L_{2l}}\,
w_{\min(B,\max(0,k-l))},
\qquad K_*=\max(N+1,B+J+1).
$$
Indeed a shape coefficient of angular degree $2k>0$ at time $m$ has $m\ge\max(N+1,k)$. Its contribution is paid from $m\lambda_{2k}$ times its absolute coefficient, times $T^m$. Division of the Section 2 commutator bound by $\lambda_{2k}$ gives the square root displayed here. The product cannot reach angular degree below $2\max(0,k-l)$, which justifies the weight. The $k=0$ commutator is zero. For $k\ge K_*$ all the weights in the maximum are $w_B$, and each square root divided by $k$ decreases, as seen by squaring. Thus the finite maximum covers every degree. An interval implementation can take the maximum of the upper endpoints of all candidates.

For the speed difference, multiply the trace difference by the full multiplier and the old trace by the multiplier difference. This gives the following sufficient replacement for the budget inequality of Section 4, with $\mathcal V^p$ computed by the unsplit comparison using only the prefix.
$$
T([\ge N]\mathcal V^p)(T)+
T\left[
 C(P+w_0O)
 +(C-C^p)(A_c+1.37 E^p)
 +(A-A^p)(A_0+0.64 E^p)
 \right]\le b .
$$
The first term includes the subtraction of the finite polynomial. The velocity difference is bounded in full. All entries now depend on the input through the fixed prefix and $b$, uniformly in the induction index $M$.

### Coefficientwise weighted operator for the prefix

There is a useful further refinement of the first term. Fix $I\ge8$, $1\le D_*<N$, and nonincreasing weights $g_i\ge1$ equal to one for $i\ge I$. Define a forcing norm by multiplying the radial supremum for angular degree $2i$ by $g_i$ before summation. A mode-specific radial row $(u_i,v_i,f_i,x_i,y_i)$ now refers to degree $2i$ alone, with a uniform row for $i\ge I$. The following rows are sufficient in addition to the formulas for $l\ge4$.
$$
\begin{array}{c|ccccc}
 i&u_i&v_i&f_i&x_i&y_i\\\hline
 0&1.38&3.14&2.62&0.64&1.28\\
 1&1.21&2.46&1.99&0.556&1.37\\
 i\ge8&0.665&2.18&0.082&0.061&1
\end{array}
$$
The first two rows follow from the low-mode interval check with 4096 cells after multiplying the derivative by $\sqrt{1+L_{2i}/3}$ and the trace by the appropriate angular weight. For the last row use Section 2 and the slightly sharper $\beta_l\le20.2/((l+2)(l+1))$, obtained by retaining the factor $(l-1)/(l+1)$ in the explicit $\beta_l$. This suffices even for the trace bound at $l=16$.

For $1\le k\le D_*$ and $i<I$, compute the Legendre coefficients of
$$
P_{2i}\,[t^k]h^0,\qquad
P_{2i}\,[t^k](\nabla_S h^0\cdot\nabla_S h^0),\qquad
P_{2i}\,[t^k]\exp(2h^0).
$$
Denote the degree $2j$ entries by $h_{jik}, z_{jik}, e_{jik}$. These are signed coefficients prior to taking absolute values. For example, the Legendre product coefficient for degrees $a,b$ into $c$ with even sum $2s$ in the triangle range is
$$
(2c+1)\frac{(s!)^2(2s-2a)!(2s-2b)!(2s-2c)!}
{(s-a)!^2(s-b)!^2(s-c)!^2(2s+1)!}
$$
by the Legendre triple integral formula. It can also be checked for all required finite degrees by multiplying the rational Legendre polynomials from the three-term recurrence and comparing their monomial coefficients. For a gradient product multiply this coefficient by $(L_a+L_b-L_c)/2$.

Put
$$
D_{jik}=\frac{u_i}{\sqrt{1+L_{2i}/3}}\,
|L_{2j}-L_{2i}|\,|h_{jik}|
+ v_i|z_{jik}|+f_i|e_{jik}|.
$$
Indeed, the commutator on a fixed input degree acts by the indicated eigenvalue difference on the **whole** projected product. Each of the other two radial factors is also common to the entire corresponding projected product. The resulting operator column bounds are valid before any summation over the input. For $i\ge I$ use the uniform row at $I$ and the bandwidth property. The weighted operator on prefix fields therefore has a coefficientwise nonnegative majorant $\widehat R$ with coefficients for $1\le k\le D_*$ given by
$$
\widehat R_k=\max\left(
\max_{i<I}\frac{\sum_j g_j D_{jik}}{g_i},
\ g_{\max(0,I-k)}[t^k](u_I q^p+v_I z^p+f_I(e^p-1))
\right).
$$
Use $[t^k]g_0R^p$ for all other orders. The factor $g_0$ covers the worst weight ratio. Thus evaluation requires only a finite polynomial correction to $g_0R^p$. Every coefficient being replaced is computed for the same scalar input as at the endpoint.

Assume $\widehat R(T)<1$. Write
$$
E_g=\frac{[>J](S_*^p+q^p U+z^pV+(e^p-1)B_f)}{1-\widehat R},\quad
T_0^p=A_0+g_0\max_i(x_i/g_i)E_g,\qquad
T_c^p=A_c+g_0\max_i(y_i/g_i)E_g.
$$
The forcing error of $W^0$ is bounded in the weighted norm by $g_0E_g$, hence in norm zero by the same quantity. The trace estimates follow immediately by dividing by each input weight. In the budget inequality of Section 5, use $\mathcal V^p=C^p T_c^p+A^p T_0^p$ both in the endpoint and the removed polynomial. Use these same $T_c^p,T_0^p$ in the multiplier differences. In $O$ use $g_0 E_g$ in place of $E^p$. The factor written there as $R-R^p$ is the **unweighted** expression
$$
1.38(q-q^p)+3.14(z-z^p)+2.62(e-e^p).
$$
Its validity uses only a single perturbation. In this variant convergence of the prefix expansion needs $\widehat R(T)<1$, while convergence of the response to the difference forcing follows separately from the trace bound. The global unweighted condition $R(T)<1$ can be dropped if both of these estimates have their own convergence proofs.

### Finite trace inequalities and improved velocity estimate

For the version with $I=8$, $D_*=12$, $g=(3.872,2.153,1.124,1,1,\ldots)$, use the preceding prefix estimate with the uniform row $(0.665,2.18,0.082,0.061,1)$ at $i\ge8$. A different subdivision is useful in the estimate of the velocity difference. Take $B=40$, with separate rows for $0\le i<40$ and a single terminal row for $i\ge40$. At $i=0,1$ use the two low rows above and at $2\le i<40$ use the explicit formula for $l=2i$. The terminal row
$$
(0.590,2.025,0.0033,0.0125,1)
$$
is valid because $l\ge80$ gives $\beta_l\le20.2/6478<0.0032$, $d_l\le1.001/l$, $\sqrt{1+L_l/3}\le0.582l$ and $L_l/(L_l-2)\le1.00031$. The last trace column follows from Section 2.

Let $w_0\ge\cdots\ge w_B>0$ now be **any** list of numbers satisfying the next finite inequalities. Define
$$
P_i=u_iq+v_i z+f_i(e-1),\qquad P_{ik}=T^k[t^k]P_i .
$$
Here $P_i$ uses the full padded inputs and the row at $i$, and the coefficients for $k\le D_*$ are independent of the padding. Put
$$
H_i^{\rm step}=
w_0\left(P_i(T)-\sum_{k=1}^{D_*}P_{ik}\right)
+\begin{cases}
\displaystyle\sum_{k=1}^{D_*}T^k\sum_j D_{jik}w_{\min(j,B)},&i<I,\\[4pt]
\displaystyle\sum_{k=1}^{D_*}P_{ik}w_{\max(0,i-k)},&i\ge I .
\end{cases}
$$
Require
$$
w_i\ge y_i+\gamma x_i+H_i^{\rm step}
\quad(0\le i\le B).
$$
For an input of exact degree $2i$ the first summand in $H_i^{\rm step}$ covers all orders above $D_*$. At the lower time orders the finite columns cover the small input modes, and the bandwidth argument covers all higher inputs. For $i=B$ the same formula works on every degree at least $2B$. The recurrence bound follows by induction on the number of perturbations and then by passage to the limit as above. Monotonicity of the list converts exact-degree estimates to estimates on the whole support above each threshold. The method used to find candidates is immaterial once the inequalities are verified, for example on rational rounded entries by directed interval arithmetic. The quantity $H_i^{\rm step}$ also bounds the higher trace terms after excluding the immediate trace, for the specified input row.

A joint estimate on the velocity differences reduces the need to pay separately for three worst-case increments. Denote the endpoint padded inputs by $\bar s=(\bar H,\bar d,\bar q)$, the prefix inputs by $s^p$, and the actual series of increment norms evaluated at $T$ by
$$
a=\left(\|u\|_{0,T},\|u\|_{1,T},\|u\|_{2,T}\right).
$$
Then $s^p+a\le\bar s$. Write $X_0=T_0^p(T)$, $X_c=T_c^p(T)$ and $E_0=g_0E_g(T)$ for the weighted prefix estimates. For a variable triple $s=(H,d,q)$ define
$$
\Phi(s)=C(s)X_c+A(s)X_0+
C(\bar s)w_0\left[S_*(s)+z(s)V+e(s)B_f+
E_0(1.38q+3.14z(s)+2.62e(s))\right].
$$
The part of the velocity difference apart from the direct commutator is bounded by $\Phi(s^p+a)-\Phi(s^p)$. This follows by the same subtraction of multilinear expansions as in Section 4, using $C(\bar s)$ as a fixed outer bound on the new trace difference. All coefficients in $\Phi$ as a function of $H,d,q$ are nonnegative. For any $\delta>0$ within the convergence domain set
$$
D_i=\frac{\Phi(\bar s+\delta e_i)-\Phi(\bar s)}{\delta},\qquad
i\in\{H,d,q\},
$$
where $e_i$ denotes a coordinate vector. On the box $0\le s\le\bar s$, each partial derivative is bounded by the corresponding forward secant by monotonicity of these derivatives. Thus $\Phi(s^p+a)-\Phi(s^p)\le D_Ha_0+D_da_1+D_qa_2$.

Let $\Lambda_k$ denote the numerator of the expression for $P/b$ in this section, that is the double sum over $j,l$ with no factor $1/\max(N+1,k)$. The following check replaces the budget inequality.
$$
\frac{T([\ge N]\mathcal V^p)(T)}{b}
+T\max\left\{
\frac{D_H}{2(N+1)},
\ \max_{1\le k\le K_*}
\frac{C(\bar s)\Lambda_k+D_H/\lambda_{2k}+D_d+D_q\lambda_{2k}}
{\max(N+1,k)}
\right\}\le1 .
$$
For $k>0$ this charges all four contributions to the same $m\lambda_{2k}$ times the shape coefficient. For $k=0$ the weight is two and only the $D_H$ term remains. The maxima remain finite because for $k\ge K_*$ each displayed summand after division by $k$ is nonincreasing. In particular $\lambda_{2k}/k=\sqrt{4+2/k}$. This yields the original bound $L_{M+1}\le b$ even if the unweighted $R(T)$ exceeds one.

### Signed velocity multiplier on the first twelve orders

For the improved certificate take $D_v=12<N$. This step sharpens the multiplier on the trace difference. Compute through $D_v$ the angular polynomials of
$$
B(t,\mu)=e^{2h^0}\cos(\sqrt t\,e^{h^0}\mu)
=\sum_{j=0}^{D_v}\frac{(-t)^j\mu^{2j}}{(2j)!}
\exp((2j+2)h^0)\pmod {t^{D_v+1}}.
$$
Since $B_0=1$, the angular coefficients of the velocity multiplier are obtained by ordinary series division
$$
M_0=1,\qquad
M_m=[t^m](\nabla_S h^0\cdot\nabla_S h^0)
-\sum_{j=1}^m B_j M_{m-j}\qquad(1\le m\le D_v).
$$
All these quantities use signed products before norms are taken. Every admitted increment $u$ starts at order $N+1$, so these coefficients are exact for the full input as well. In the fixed outer factors replace $C(\bar s)$ and $A(\bar s)$ by
$$
C_* = C(\bar s)-([\le D_v]C^p)(T)+\sum_{m=0}^{D_v}|M_m|_0T^m,\qquad
A_* = A(\bar s)-([\le D_v]A^p)(T)+\sum_{m=0}^{D_v}|M_m|_1T^m .
$$
Each sum is over individual norms. The corresponding removed coefficients coincide with those of the padded series because the padding is supported above $N$. The higher coefficients retain the original absolute majorant. Consequently take $\gamma=A_*/C_*$ in the finite trace inequalities, use $C_*$ as the fixed factor before $w_0$ in $\Phi$ and before $\Lambda_k$ in the final maximum. Keep the variable functions $C(s),A(s)$ unchanged inside $\Phi$, as well as the entire prefix calculation of $\mathcal V^p$. In particular no derivative is taken through a subtracted norm. Only $C_*$ and $A_*$ at the padded endpoint are needed.

For $T=3/4$, the two added sums are about $1.41758236360842$ and $0.823216579200786$. The accompanying auxiliary checker independently expands the secant, multiplies ordinary polynomials in $X=\mu^2$ and uses $4X(1-X)(\partial_X h)^2$ for the gradient square. It projects by integration of monomials against the Rodrigues polynomials. This gives a second computation of the two sums without Gaunt multiplication or the division recurrence. It shares the same input shape routine. With the optional package comparison enabled, it checks overlap for all 26 norm enclosures and the 3168 signed angular entries used in the operator columns. From the package directory after obtaining the pinned inputs, run `python check_lemmas.py upstream --mode-limit 24 --package .`.

### Numerical specialization

The particular parameters audited here are
$$
N=80,\quad J=22,\quad M_r=190,\quad I=8,\quad
D_*=D_v=12,\quad B=40,\quad
g=(3.872,2.153,1.124,1,1,\ldots),\quad
T=3/4,\quad b=9/10000 .
$$
For the field, $2^{-218}$ exceeds the error bound in Section 3. The finite prefix includes all $299$ angular and temporal field entries from $j=0$ through $22$. A run with the stated weights and forward step $10^{-13}$ yielded a weighted operator bound below $0.876$, padded $H<0.105$, $d<0.227$, $q<0.620$, and budget ratio below $0.979$. These rounded summaries are for orientation. The reproducible interval calculation, including the actual trace weights, is needed for the numerical inequalities. The proof uses the common ratio bound on every induction step, so the resulting admissibility interval is $n>K/\sqrt{3/4}$, and $K/\sqrt{3/4}<5.188543$ follows by bounding the same scalar root.

## 6. Geometry and exact transparency

An estimate that closes the induction gives $\sum_{m>N}m|h_m|_cT^m\le b$. In particular the log radius tail is bounded in supremum norm by $b/(2(N+1))$ on the closed disk. For every $|t|<T$ the sum is smooth in angle. In fact rotations act unitarily on degree-$l$ spherical harmonics with frequencies of absolute value at most $l$ about every axis. The addition theorem represents $P_l$ as a matrix coefficient between unit vectors, so each ordered product of $j$ unit rotation derivatives costs at most $l^j$. The angular degree at order $m$ is at most $2m$ and the resulting polynomial factors preserve uniform convergence on every smaller disk. The rotation fields span the tangent spaces. Taking two derivatives along unit speed great circles yields $\|\nabla_S^2 h\|_{\mathrm{op}}\le q(T)<1$ for real $0<t<T$.

The gauge $\rho(x)=|x|e^{-h(x/|x|)}$, extended continuously by zero, has a zero radial Hessian direction by homogeneity. On the orthogonal plane its Hessian is
$$
\frac{e^{-h}}{|x|}\big(I-\nabla_S^2 h+\nabla_S h\otimes\nabla_S h\big)>0 .
$$
Its restriction to any line missing the origin is strictly convex, and on a line through the origin it is linear on the two rays with strictly ordered slopes. Thus its unit sublevel is convex and its boundary contains no line segment. The interior is nonempty, bounded, strictly convex and has smooth boundary with the required symmetries.

For each real unit $\theta$, the radial primitive of $r^2\cos(\sqrt t\,r\mu)e^{-iKr\theta\cdot\omega}$ is entire in the upper radius and in $t$, and uniformly bounded on compact subsets with $\omega$ on the sphere. Composing with $e^h$ and integrating in $\omega$ gives an analytic moment on $|t|<T$. All its Taylor coefficients vanish by Section 1. It therefore vanishes identically. Dilation by $\sqrt t$ at $t=Q/n^2<T$ multiplies this integral by $t^{3/2}$ and gives exactly the desired physical integral with $\cos z$ and frequency $n$. On the closed body, $|z|\le \sqrt T\exp H(T)<\pi/2$.

The construction yields a family of shapes, with a different scale and log radius at each index. Section 7 records precisely which parts of the argument are formalized.

## 7. Exact statement and relation to the Lean development

The result concerns the definition in [Physics Commons issue 3677](https://github.com/OpenRSI-Foundation/physics-commons/issues/3677). For each real $n>2K/\sqrt3$ there exists a nonempty bounded strictly convex open $D\subset\mathbb R^3$ with smooth boundary, invariant under rotation around the third axis and under reflection of the third coordinate. Its closure lies in $|x_3|<\pi/2$, and
$$
 \int_D \cos(x_3)e^{-in\langle\theta,x\rangle}\,dx=0\qquad(\theta\in S^2).
$$
Thus $n_*\le2K/\sqrt3$. Taking $K<4.49341$ already gives $2K/\sqrt3<5.188543$ by squaring. The argument does not assert feasibility at the endpoint $2K/\sqrt3$.

### Finite numerical statements

The integers in the input tables represent upper bounds in units of $10^{-26}$. The final transfer and charge tables in [Tables.lean](lean/Tables.lean) use $s=10^{12}$. A row consisting of an integer $a$ and integers $b_i$ represents $a/s+\sum_i (b_i/s)w_i$. The weights are fixed positive rationals, represented exactly at this denominator. All cost coefficients are rounded up. No angular costs are subtracted after rounding. The trace rows use $a/s$ to bound $y_i+\gamma x_i$ and the remaining coefficients to bound $H_i^{\rm step}$. The charge rows represent the expressions in the maximum in Section 5 with $C_*$ in place of $C(\bar s)$. The first charge row covers zero, the next 80 cover $1\le k\le80$, and the final one covers $k\ge81$ by the monotonicity argument. In the formal calculation each time-power series uses real coefficients. Arb intervals enclose both the low Taylor projection and the evaluation of that same majorant. In particular, polynomial corrections and differences are formed before extracting one-sided endpoints.

Here are two independent levels of precision for the last multiplication. The interval evaluation gives
$$
 T([\ge80]\mathcal V^p)(T)<9.668\cdot10^{-6},
 \qquad \max_k {\rm charge}(k)<1.290010,
 \qquad L_{M+1}/b<0.979.
$$
The weaker inequalities used by Lean are sufficient. Each of the 41 transfer rows is strictly below its input weight. All 82 charge rows are below $13/10$. The integers enclosing the full velocity from above and the removed polynomial from below give
$$
 \frac34\left(\frac{1558177499890-1558164609337}{10^{12}}
       +\frac{13}{10}\frac9{10000}\right)
   =0.00088716791475 < 0.0009 .
$$
The Lean proofs check the decimal input tables by exact integer arithmetic, with [Dot.lean](lean/Dot.lean) converting their arithmetic to real sums. The auxiliary [HighModes.lean](lean/HighModes.lean) proves that the last bucket applies for all $k\ge81$. In its tail_charge lemma set $a=D_H$, $b=D_d$, $c=D_q$, $p_{jl}=C_* w_{40} T^j a_{jl}$ and $z_{jl}=2L_{2l}$. The symbol $L(k)$ in this module means $L_{2k}$. The application of this lemma to the analytic forcing is part of the mathematical proof of TableRows below.

### Construction of the finite-section hypothesis

In [Result.lean](lean/Result.lean) put $P(t)=h^0(t)$, $H_j=h_{81+j}$, $A_j=(81+j)|H_j|_c$ and $V_j=[t^j]\mathcal V^p$. Extend all shapes by homogeneity off zero, with value zero at the origin. Take any $m$ and any padded polynomial in the hypothesis of TableRows. It bounds all the required nonnegative coefficients through $M=80+m$ and spends exactly $b$. The comparisons in Section 5 apply unchanged to slack in the earlier coefficients of the padding, as only the first 12 orders and its endpoint value enter the trace inequalities.

For clarity, let $G$ denote the actual difference forcing of $W-W^0$ in the ball coordinates. Then $G=\Delta+\mathcal B_h\mathcal L^{-1}G$. Keep orders through $M$ in this equation. Let $X_i$ be $C_*$ times the sum over retained time orders of the radial supremum norms of the coefficients of $G$, weighted by $T^j$ and grouped by $\min(i',40)=i$ for input degree $2i'$. Let $Z_k$ be the sum of the actual $m'|u_{m',2k'}|\max(2,\lambda_{2k'})T^{m'}$ grouped by $\min(k',81)=k$. Here $u_{m',2k'}$ is the scalar coefficient of $P_{2k'}$ in the shape increment. Then both vectors are nonnegative and $\sum_k Z_k\le b$.

Multiplying the finite equation by the weights gives
$$
 \sum_i w_i X_i\le C_*\|\Delta\|_{w,T}
                +\sum_i H_i^{\rm step} X_i .
$$
Here the weighted norm uses $w_{\min(i,40)}$, and dropping truncations on the nonnegative majorants is legitimate. In the velocity difference, the multiplier change costs at most
$$
 J_0=(C(s^p+a)-C(s^p))X_c+(A(s^p+a)-A(s^p))X_0 .
$$
In this formula $X_c,X_0$ are the two scalar prefix trace estimates of Section 5, distinct from the vector just defined. The trace of the changed field costs at most $\sum_i(y_i+\gamma x_i)X_i$. Also $J_0+C_*\|\Delta\|_{w,T}\le\sum_k{\rm charge}(k)Z_k$ by the direct commutator and forward-secant estimates. Adding the finite equation inequality to the velocity comparison proves TableRows with the rounded entries. This derivation only uses the aggregate weighted inequality. In particular no transfer of the full mass into a specific lower mode is assumed.

### Remaining hypotheses

The finite prefix satisfies the shape bounds with $M_0=0.105$ and $q_0=0.620$. AngularData follows from the addition theorem, the degree bound and the rotation estimates of Section 6. In detail, for $x\ne0$, multiply each homogeneous coefficient by the same smooth radial cutoff supported on a compact annulus away from zero and equal to one near $x$. On this annulus Cartesian derivatives are sums of ordered rotation derivatives of the homogeneous angular factor with bounded smooth coefficients. The product rule for the cutoff gives bounds $C_j(81+k)^j A_k$ on derivatives of order $j$. For $X=x+sv\ne0$, put $B=\langle X,v\rangle$ and $R=|X|^2$. The unit direction $X/|X|$ has speed squared $(R|v|^2-B^2)/R^2$. Its covariant acceleration equals $-2B/R$ times its velocity by direct differentiation. Consequently the second angular derivative bound gives exactly the line inequality used in [Gauge.lean](lean/Gauge.lean) and [Series.lean](lean/Series.lean). The gauge in Lean is the square of the one in Section 6 and defines the same unit sublevel.

The moment hypothesis is the real restriction of the holomorphic extension proved above. The integral is needed at positive $t$ only and the Taylor coefficients are calculated at zero. These analytic constructions, the validity of the interval inputs, and the proof of TableRows in this section are outside the Lean kernel. The theorem StandingWave.pc90467 proves the conclusion from them. No hypothesis asserts feasibility of a refractive index or any upper bound on the infimum.
