# A finite-sample EM estimate for the strict arithmetic learner

For the polynomial-time conclusion of Theorem 1.1, a second-moment bound suffices for sample EM. The bound below is uniform in all component locations and absolute scales. It combines a local population EM contraction in the metric of Kwon and Caramanis, equation (9), with an independent concentration argument. Appendix A of the strict manuscript proves that contraction from Gaussian affinity under the stated public separation. [Population proof supplement](LocalEM.md) · [Kwon and Caramanis, pp. 8 and 48–63](https://proceedings.mlr.press/v125/kwon20a/kwon20a.pdf#page=48)

## A moment bound independent of the configuration of means

Fix any estimate in the basin, with weights $a_i$ summing to one, means $m_i$ and positive standard deviations $h_i$. For $X$ drawn from the true mixture let $J$ be its latent label and $G=(X-\mu_J)/\sigma_J$. Conditionally on $J$, the vector $G$ is standard Gaussian in dimension $d$. Write $z_i=(X-m_i)/h_i$, $u_i=\|z_i\|^2/2$, and $w_i$ for the exact normalized EM responsibility. Throughout, $s\ge1/\pi_{\min}$ and $R\ge\sigma_{\max}/\sigma_{\min}$.

Consider the contribution from component $J$ to the denominator of $w_i$. The basin gives $a_J\ge1/(2s)$, $h_J/h_i\le\sqrt3 R\le2R$, and $u_J\le(\|G\|+1/2)^2\le 2\|G\|^2+1/2$. Hence

$$
w_i\le \min\{1,\exp(H-u_i)\},\qquad
H=\log(2s)+d\log(2R)+u_J.
$$

For $0\le u_i\le H$, we have $w_i u_i\le H$. If $u_i=H+v$ with $v>0$, then $w_i u_i\le (H+v)e^{-v}\le H+1$. In either case $w_i\|z_i\|^2\le 2(H+1)$. As $r\le 1+r^2$ for $r\ge0$, the absolute value or Euclidean norm of each of

$$
w_i,\qquad w_i z_i,\qquad w_i\|z_i\|^2
$$

is bounded by $3+2H\le L+4\|G\|^2$, where $L=4+4s+4dR$. The loose bound for $L$ uses $\log x\le x$. Since $\mathbb E\|G\|^4=d(d+2)$, the second moment of the absolute value or norm of every displayed quantity is bounded by the public integer

$$
V=2L^2+32d(d+2).
$$

## From empirical moments to an EM update

Let $A,B,C$ be the population expectations of the three quantities in the preceding display, and $A',B',C'$ their means on a batch of $N$ fresh samples. For a scalar or Euclidean random vector with second moment at most $V$, independence gives $\mathbb E\|\bar Y-\mathbb EY\|^2\le V/N$. Markov's inequality and a union bound give simultaneous errors at most $\tau$ in the three moments for every component except with probability at most $3kV/(N\tau^2)$.

The population contraction gives $D^+_{\rm pop}\le\gamma D\le 1/2$ for an absolute $0\le\gamma<1$ under the stated separation. The centered update formulas now imply $A\ge1/(2s)$, $\|B/A\|\le\sqrt2$, and $C/A\le3d+2$. Indeed, $B/A=(m_i^+-m_i)/h_i$, the two means lie within $\sigma_i/2$ of the true mean, and $h_i^2\ge\sigma_i^2/2$. The second-moment identity is $C/A=d(h_i^+)^2/h_i^2+\|B/A\|^2$.

Suppose $\tau\le1/(40s)$. Then $A'\ge1/(4s)$. Subtracting the two mean ratios gives a norm bound of $4s(1+\sqrt2)\tau\le10s\tau$. Subtracting the second-moment ratios gives $4s(1+3d+2)\tau\le24sd\tau$. The absolute change in the squared mean-ratio norm is at most $10s\tau(2\sqrt2+10s\tau)\le31s\tau$. The resulting errors in a component's weight, mean and variance, with the normalization used by $D$, are at most

$$
s\tau,\qquad \sqrt{3/2}\,10s\tau,\qquad
\frac{3}{2\sqrt d}(24sd\tau+31s\tau).
$$

Their maximum is at most $200s\sqrt d\,\tau$. This comparison uses the population outputs in the denominators and the empirical weights as estimated denominators. It applies at every fixed input in the basin.

## An explicit fresh-batch budget

Use the manuscript's iteration count $T$. For statistical tolerance $0<\beta\le1$ take

$$
\tau=\frac{\beta}{200s(d+1)},\qquad
N=\left\lceil\frac{300kTV}{\tau^2}\right\rceil.
$$

Condition on the past at each step which is still in the basin. The fresh-batch failure probability is at most $0.01/T$. Summing over those steps, with failure probability at most $0.01$, every such empirical exact-EM output satisfies $D^+_{\rm ex}\le\gamma D+\beta$. This is the strict manuscript's one-step estimate with $K=1$. Its numerical update comparison uses the exact sample output as reference and can then be applied on the same intersection of events. The independent bound on Gaussian norms in the manuscript still holds after substituting the new $N$ into $W^2=1000dNT$.

Section 9 of the strict manuscript uses this batch schedule. The factor $V$ introduces polynomial dependence on the public scale-ratio bound $R$. All counts are polynomial in the original public inputs.
