# Population contraction for separated spherical mixtures

Let $P$ have density $p=\sum_i\pi_i g_i^*$ in $\mathbb R^d$, with $g_i^*=N(\mu_i,\sigma_i^2I)$. Suppose $k\ge3$, $\pi_i\ge 1/s$, $s\ge k$, $R\ge1$, and

$$
\|\mu_i-\mu_j\|\ge C_{\rm sep}(\sigma_i\vee\sigma_j)\sqrt{\log(sR)}
\qquad(i\ne j).
$$

For positive candidate variances $v_i$, simplex weights $a_i$ and means $m_i$, let

$$
D=\max_i\max\left\{\frac{|a_i-\pi_i|}{\pi_i},
\frac{\|m_i-\mu_i\|}{\sigma_i},
\frac{\sqrt d\,|v_i-\sigma_i^2|}{\sigma_i^2}\right\}.
$$

**Proposition.** For a universal choice of $C_{\rm sep}$, if $D\le1/2$, the exact population EM update satisfies $D^+\le D/4$. The proof covers simultaneous estimation of all three parameters and uses the population expectation under $P$.

## A change of measure uniform in dimension

Interpolate the weights, means and **variances** linearly from the truth at $t=0$ to the candidate at $t=1$. At time $t$ write $h_i=\sqrt{v_i(t)}$, $g_i=N(m_i(t),h_i^2I)$, $q=\sum_i a_i(t)g_i$, and $Q(dx)=q(x)\,dx$. All interpolates are in the basin. For one matched component set $e=h_i^2/\sigma_i^2-1$ and $b=(m_i(t)-\mu_i)/\sigma_i$, so $|e|\le1/(2\sqrt d)$ and $\|b\|\le1/2$. With $r=1/3$, a Gaussian integral gives

$$
\int (g_i^*/g_i)^{1+r}g_i
=\left[\frac{(1+e)^{1+r}}{1+(1+r)e}\right]^{d/2}
\exp\left(\frac{r(1+r)\|b\|^2}{2[1+(1+r)e]}\right).
$$

To check the identity, change variables to $y=(x-\mu_i)/\sigma_i$. The exponent in the integral is $-(1+r)\|y\|^2/2+r\|y-b\|^2/[2(1+e)]$ and its quadratic coefficient in absolute value is $[1+(1+r)e]/[2(1+e)]$. Completing the square gives the display. The denominator $1+(1+r)e$ is at least $1/3$. The log of the bracket, $(1+r)\log(1+e)-\log(1+(1+r)e)$, and its first derivative vanish at zero. Its second derivative is absolutely bounded on $[-1/2,1/2]$. Since $de^2\le1/4$, the display is bounded by a universal constant.

With $w_i=a_i(t)g_i/q$, the density ratio $p/q$ equals $\sum_i w_i(\pi_i/a_i(t))(g_i^*/g_i)$. Jensen's inequality for the weights $w_i(x)$, followed by integration against $Q$, gives

$$
\|p/q\|_{L^{4/3}(Q)}^{4/3}
\le\sum_i a_i(t)(\pi_i/a_i(t))^{4/3}\int(g_i^*/g_i)^{4/3}g_i
\le C .
$$

Here $a_i(t)\ge\pi_i/2$. All constants in this proof are universal.

## Local moments and overlap

For each $i$ consider these scalar functions $F_i$ of an observation:

$$
1,\qquad \langle u,X-\mu_i\rangle/\sigma_i\quad(\|u\|=1),\qquad
\frac{\|X-\mu_i\|^2/\sigma_i^2-d}{\sqrt d}.
$$

Each satisfies $\|F_i\|_{L^{16}(g_i)}\le C$ uniformly in $i,t,d,u$. Indeed, under $g_i$, $(X-\mu_i)/\sigma_i=b+\sqrt{1+e}\,G$ for standard Gaussian $G$. The directional linear term has bounded sixteenth moment. The centered quadratic term is

$$
(1+e)U+e\sqrt d+
\frac{2\sqrt{1+e}\langle b,G\rangle+\|b\|^2}{\sqrt d},
\qquad U=\frac{\|G\|^2-d}{\sqrt d}.
$$

For $|\lambda|\le1/4$, the one-dimensional Gaussian integral and independence give $\mathbb E e^{\lambda U}=e^{-\lambda\sqrt d}(1-2\lambda/\sqrt d)^{-d/2}\le e^{2\lambda^2}$. The inequality follows from $-\log(1-x)-x\le x^2$ for $|x|\le1/2$. In particular $\mathbb E e^{|U|/4}\le 2e^{1/8}$, hence $\mathbb E|U|^{16}\le 2e^{1/8}4^{16}16!$.

Write a dot for the derivative along the interpolation. The unnormalized log-score derivative $S_l=\partial_t\log(a_l(t)g_l(X))$ is

$$
S_l=\frac{\dot a_l}{a_l(t)}+
\frac{\langle\dot m_l,Z_l\rangle}{h_l}+
\frac{\dot v_l}{2h_l^2}\big(\|Z_l\|^2-d\big),
\qquad Z_l=(X-m_l(t))/h_l.
$$

Under $g_l$, $Z_l$ is standard Gaussian. The coefficients obey $|\dot a_l|/a_l(t)\le2D$, $\|\dot m_l\|/h_l\le\sqrt2D$, and $|\dot v_l|/(2h_l^2)\le D/\sqrt d$. Thus $\|S_l\|_{L^{16}(g_l)}\le CD$.

For $i\ne j$ the overlap of their responsibilities under $Q$ is the Gaussian affinity

$$
\mathbb E_Q\sqrt{w_iw_j}
=\sqrt{a_i(t)a_j(t)}
\left(\frac{2h_i h_j}{h_i^2+h_j^2}\right)^{d/2}
\exp\left(-\frac{\|m_i(t)-m_j(t)\|^2}{4(h_i^2+h_j^2)}\right).
$$

This follows by completing the square in $\int\sqrt{g_i g_j}$. Put $\Delta=\|\mu_i-\mu_j\|$ and $\sigma=\sigma_i\vee\sigma_j$. The displacement of the two means reduces their distance by at most $\sigma$. Taking $C_{\rm sep}$ large enough that $\Delta\ge2\sigma$ gives $\|m_i(t)-m_j(t)\|\ge\Delta/2$. Also $h_i^2+h_j^2\le3\sigma^2$. Thus the last display is at most $\exp[-\Delta^2/(48\sigma^2)]$.

## Differentiating a population responsibility

Pointwise, $\partial_t w_i=\sum_{j\ne i}w_iw_j(S_i-S_j)$. Fix $l\in\{i,j\}$. Since $w_i,w_j\in[0,1]$,

$$
w_iw_j |F_iS_l|\le
(w_i|F_i|^{16})^{1/16}
(w_l|S_l|^{16})^{1/16}
(\sqrt{w_iw_j})^{1/8}.
$$

Multiply by $p/q$ and apply Hölder under $Q$ with exponents $4/3,16,16,8$. The identity $\mathbb E_Q[w_i f]=a_i(t)\mathbb E_{g_i}f$ puts each sixteenth moment under its own Gaussian. The preceding bounds give

$$
\mathbb E_P[w_iw_j |F_iS_l|]
\le CD\,\exp[-\Delta^2/(384\sigma^2)].
$$

This handles an arbitrarily large distance between means in the first and second moments. Set $\varepsilon=1/16$. Summing over $j\ne i$ bounds $\mathbb E_P|F_i\,\partial_t w_i|$ by $2CkD(sR)^{-C_{\rm sep}^2/384}$. Choose $C_{\rm sep}$ so that $2C\,3^{2-C_{\rm sep}^2/384}\le\varepsilon$ and $C_{\rm sep}^2/384\ge2$. Since $ks\le(sR)^2$, $sR\ge3$ and $\pi_i\ge1/s$, the bound is at most $\varepsilon\pi_iD$. It is uniform in $t$. Each responsibility is continuously differentiable pointwise on the compact interpolation interval. The uniform integral estimate makes the absolute derivative integrable on $[0,1]\times P$, justifying integration of the pointwise fundamental theorem and exchange of integrals.

## Recovering the three parameters

All expectations below are under $P$. At $t=1$ let

$$
A_i=\mathbb Ew_i,\qquad B_i=\mathbb E[w_i(X-\mu_i)/\sigma_i],\qquad
C_i=\mathbb E\left[w_i\frac{\|X-\mu_i\|^2/\sigma_i^2-d}{\sqrt d}\right].
$$

At $t=0$ these expressions equal $\pi_i,0,0$ because $p w_i(0)=\pi_i g_i^*$. Integrating the derivative bound for each of the three target functions gives $|A_i-\pi_i|,\ \|B_i\|,\ |C_i|\le\varepsilon\pi_iD$. The bound on $\|B_i\|$ follows by taking the supremum over deterministic unit directions.

The population weight is $A_i$, and $(m_i^+-\mu_i)/\sigma_i=B_i/A_i$. The normalized variance error satisfies the identity

$$
\sqrt d\left(\frac{v_i^+}{\sigma_i^2}-1\right)=\frac{C_i}{A_i}
-\frac{\|B_i/A_i\|^2}{\sqrt d}.
$$

As $A_i\ge\pi_i(1-\varepsilon D)\ge\pi_i/2$, the normalized weight and mean errors are bounded by $\varepsilon D$ and $2\varepsilon D$. The absolute normalized variance error is at most $2\varepsilon D+4\varepsilon^2D^2\le(2\varepsilon+2\varepsilon^2)D\le D/4$. This proves the proposition.
