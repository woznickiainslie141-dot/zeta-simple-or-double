# 有序 Gram 极限的精确求值

这里说明从 `Gram979.fixedCoefficient` 到 22 阶有理矩阵的计算。变量 $m,n$ 是两个探测器所用的单项式幂次，$r,s$ 是标记幂次，0 表示无标记。$i,j$ 分别取 1 或 2，$d$ 取 0 或 1。计算固定在端点 $\theta=1/2$。与归一化有关的系数全部保留在外层。

## 有界线性泛函

取 $R=4/50$、$\rho=1/100$，以 $e$ 沿中心在原点且半边长为 $R$ 的正向方形边界积分。$a,b,t$ 的柯西系数在半径 $\rho$ 的圆上计算。记 $S=e+b$。对上述四个紧集乘积上的连续复函数 $F$，取

$$
\Lambda_{ijd}(F)=\frac1{2\pi\mathrm i}\oint
\exp(e) [a^i][b^j][t^d]
\frac{S F(e,a,b,t)}{e(S+a)(S+t)}\,de.
$$

[HResidue.lean](../proof/Finite979/HResidue.lean) 把这个式子构造成有界复线性映射 `op`。内层的分母在轮廓上处处非零，因为 $|e|\geq 8\rho$。令 $F=e^E a^A b^B t^T S^K$，若 $A>i$、$B>j$ 或 $T>d$ 则泛函为零。其余情况下令

$$
M=i-A+d-T,\qquad P=K-1-M,\qquad N=j-B-P-E.
$$

先取 $t$ 的系数，再交换 $a,b$ 的积分次序并取 $a$ 的系数，所得函数仅含 $b$ 的单项式和 $S$ 的整数幂。取 $b$ 的系数需要广义二项式系数。最后用方形上的柯西公式取指数函数的泰勒系数。因此

$$
\Lambda_{ijd}(F)=
\begin{cases}
(-1)^M \binom P{j-B}/N!,& N\geq 0,\\
0,&N<0.
\end{cases}
$$

由于 $N=i+j+d+1-(E+A+B+T+K)$，所有总次数至少为 7 的项都消失。[HSeries.lean](../proof/Finite979/HSeries.lean) 使用连续线性映射保持级数和的性质，因而可以对每个指数因子分别只保留 0 至 6 次项。这一步没有尾项误差。

## 有序核

两个单项式的标记位置写作 $x,y$，累计平移写作 $U,V$，二者均不超过 1。公共尺度取 $1/2$ 后，令 $X=1-U-v$、$Y=1-V-v$。左因子和右因子分别是

$$
A_m(X)=2mX^{m-1}+SX^m,
$$

$$
R_n(Y)=2nY^{n-1}+(a+t)Y^n+\frac{at}{2(n+1)}Y^{n+1},
\qquad
Q_n(Y)=R_n(Y)+e\int_0^{Y/2}\exp(Su)R_n(Y-2u)\,du .
$$

这是直接化简公开定义 `Dker` 的结果。代入 $(\alpha,\nu,\beta,w)=(a+b,b,t,b)$ 后，三个卷积核依次为 $e\exp(Su),t,a$。把后两个常值核连同它们的卷积合并，再用卷积结合律，即得 [HCv.lean](../proof/Finite979/HCv.lean) 的 `qfull_eq`。此处只在 $0\le v\le 1-\max(U,V)$ 上使用结合律，故每个卷积的积分长度均非负。

定义

$$
\Phi(x,y)=\exp(-Sx/2)\left[-\exp(Sy/2)+\exp(by/2)-1+
                  \exp(-ty/2)+\exp(-ay/2)\right].
$$

去掉两个单项式各自的实系数后，要对

$$
\frac12\int_0^{1-\max(U,V)}\Phi(x,y)A_m(X)Q_n(Y)\,dv
$$

作单纯形积分和有符号求和。这里的 $1/2$ 是换元的雅可比因子。紧轮廓乘积上的连续函数构成巴拿赫代数。在这个代数中同时施行积分，可以把点值映射或 $\Re\Lambda_{ijd}$ 分别移到每个积分号内。前者复原公开的 `CoreKernel2`，后者得到实系数的有限和。单纯形积分与连续线性映射的交换由 [HBox.lean](../proof/Finite979/HBox.lean) 验证。

## 实有限和

两小段指数级数 $\exp(-Sx/2)$、$\exp(\cdot y/2)$ 的阶数记作 $p_a,p_b$。卷积内指数级数的阶数记作 $h$。其单项式积分公式为

$$
\int_0^{Y/2}\frac{u^h}{h!}(Y-2u)^q\,du
=\frac{q!}{2^{h+1}(q+h+1)!}\,Y^{q+h+1}.
$$

于是只需要计算

$$
x^{p_a}y^{p_b}I_{p,q'}(U,V),\qquad
I_{p,q'}(U,V)=\int_0^{1-\max(U,V)}(1-U-v)^p(1-V-v)^{q'}\,dv.
$$

无卷积时 $q'=q$，有卷积时 $q'=q+h+1$。这些单项式的盒积分由 `Raw979.HIntegral` 对接公开的单纯形积分公式。左右都有标记时，按公共左标记、公共右标记和两者共同出现的几种情形展开，有

| 共同积分核的幂次列表 | 剩余左、右标记 | 符号 |
|---|---|---|
| 空 | $r,s$ | 正 |
| $r-1$ | $0,s$ | 负 |
| $s-1$ | $r,0$ | 负 |
| $r-1,s-1$ | $0,0$ | 正 |
| $r+s-1$ | $0,0$ | 正 |

无标记的一侧不得转入共同积分，删除相应行。最后一行来自同一个素数的合并，核为 $X\cdot X^{r-1}\cdot X^{s-1}=X^{r+s-1}$。此合并项没有重数二。每个正标记 $r$ 还给出全局系数 $-2^{-r}$。这是归一化探测器带来的系数，与表中的符号分开计算。

记 `Raw979.HFormula` 中定义的实值函数 `Gram979.hPacket` 为 $P_{ijd}(m,n,r,s)$，则目标矩阵的一项为

$$
i!\,j!\,[P_{ij0}(m,n,r,s)+P_{ij1}(m,n,r,s)+P_{ji1}(n,m,s,r)].
$$

[gram.py](../verification/gram.py) 可独立复算 484 个有序位置。最后一项交换探测器、幂次及标记。该计算不预设有序主项对称。

## 独立的盒积分复核

令共同积分核的幂次为 $e_1,\ldots,e_k$，剩余标记为 $u,w$。若 $u=0$ 且 $p_a>0$，或 $w=0$ 且 $p_b>0$，则盒积分为零。其余情况下记 $a'=u+p_a$、$b'=w+p_b$、$D=p+q'+a'+b'$。定义 $L(0,p)=1$ 以及 $L(a,p)=(a-1)!\,p!/(a+p)!$（$a>0$）。所需盒积分可以直接写成

$$
L(a',p)L(b',q')
\frac{D!\,\prod_{\ell=1}^k e_\ell!}
{(D+1+\sum_{\ell=1}^k(e_\ell+1))!}.
$$

设共同变量之和为 $c$。先固定 $v\in [0,1-c]$，两个剩余标记的积分独立，区间均为 $[0,1-c-v]$。两次贝塔积分给出 $L(a',p)L(b',q')(1-c-v)^D$。对 $v$ 积分，再对共同变量作单纯形积分即得上式。独立脚本采用这个阶乘公式，Lean 则逐项对接公开库的盒积分定理。

## Lean 结果

[HChecks.lean](../proof/Raw979/HChecks.lean) 把 484 个有序位置分成 28 组。通过自然数的分情况求值，参数相同的矩可以共享计算。引理 `gramC_eq` 证明这种求值方式给出的结果等于原公式。每一组都用 `decide +kernel` 核验，两个方向分别入证。最终得到的 `Gram979.EndpointQ.points_checked` 与前版陈述一致。

[HEndpoint.lean](../proof/Finite979/HEndpoint.lean) 的 `Gram979.Endpoint.gram_formula` 把端点展开成 `Gram979.hGram`。`Gram979.Endpoint.gram_eq` 再调用 `Raw979.HResult`，得到对所有 $i,j\in\operatorname{Fin}(22)$ 成立的

$$
\texttt{gram}\ 1\ i\ j = \texttt{Finite979.H.real}\ 22\ i\ j .
$$

[HContinuous.lean](../proof/Finite979/HContinuous.lean) 的 `Gram979.Endpoint.gram_lim` 给出相应的左极限。这两条结论都已在 Lean 4.35.0 中核验，`#print axioms` 仅列出 `propext`、`Classical.choice`、`Quot.sound`。它们处理解析主项的连续性和取值。把带权零点平均与这个主项联系起来的证明见[GramFinal.lean](../proof/GramFinal.lean)。
