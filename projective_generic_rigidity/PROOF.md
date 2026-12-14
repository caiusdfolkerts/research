# How the proof in Lean works

The two results in [Main.lean](source/Rigidity/Main.lean) have the hypotheses of Theorems 1.1 and 1.2 in the [paper](paper.pdf). The proof below works in all dimensions $d\ge 3$ at once. Its induction is on the dimension of a face of the polar. It uses no general rigidity theorem for polytopes as an input.

## The projective pencil

Translate the vertex centroid to the origin and use the equations $a_F\cdot p_i=1$ on facets. Choose a unit vector $e$ such that $\ell_i=e\cdot p_i$ is nonzero at every vertex, and let $\Pi$ project onto $e^\perp$. For $s\ne 0$ the projective map with vertex images

$$
p'_i=\frac{s^{-1}\Pi p_i+e}{\ell_i}
$$

has an invertible homogeneous matrix. Its denominators can have different signs. We use this map to certify a rank bound by a nonzero determinant, so admissibility will only be needed later.

Call a list of numbers on a facet *linear* if its entries have the form $p_i\cdot y_F$ for one vector $y_F$ on that facet. This includes constants since $a_F\cdot p_i=1$. [WitnessTransport.lean](source/Rigidity/WitnessTransport.lean) injects the full motion space of the image into the original edge motions $u$ for which

$$
p_i\cdot u_i+t\, a_F\cdot\Pi u_i
\quad (i\in F)
$$

is linear on each facet, with $t=s^2$. Both the limiting equations and their first variation admit all Euclidean motions. [RelativePerturbation.lean](source/Rigidity/RelativePerturbation.lean) reduces injectivity modulo these motions for small nonzero $t$ to a question at zero. If $u$ solves the limiting equations and a first-order correction can cancel the variation, must $u$ be Euclidean?

## What the stress detects

The symmetric stress $M$ is supported on the diagonal and the edges. It annihilates every column of the vertex matrix $p$. On the hyperplane $\mathbf 1^T M z=0$ we have

$$
z^T M z\le 0,
\qquad z^T M z=0 \ \Longrightarrow\ z_i=p_i\cdot v
\text{ for some }v.
$$

Two work identities connect this scalar assertion to the pencil.

1. For a limiting motion put $z_i=p_i\cdot u_i$. The edge equations give $\mathbf 1^T M z=0$, and [radial work](source/Rigidity/RadialWork.lean) gives $z^T M z=0$. Subtracting the translation $v$ leaves a coned motion $w$, meaning $p_i\cdot w_i=0$ at every vertex.
2. [Angular work](source/Rigidity/AngularWork.lean) gives $\sum_i(Mw)_i\cdot q_i=0$ whenever $a_F\cdot q_i-\beta_i$ is linear on each facet for a single list $\beta$ of vertex values. Taking $q$ constant puts every coordinate column of $w$ in the hyperplane above. The first-order correction permits $q_i=\Pi w_i$, with $\beta_i$ given by the radial values of the correction.

Consequently the stress energies of the projected columns sum to zero. Each one vanishes, so $\Pi(Mw)_i=0$ for every $i$. The coned edge equations give $p_i\cdot w_j=-p_j\cdot w_i$ on edges, hence $p_i\cdot(Mw)_i=0$ by equilibrium. Since $e\cdot p_i\ne0$, even the missing component of $(Mw)_i$ vanishes. All columns of $w$ are therefore linear in $p$. Each vertex together with its neighbours spans the ambient vector space, so the coned equations force the linear map to be skew. This proves the required implication in [PolarCriterion.lean](source/Rigidity/PolarCriterion.lean) and [OrbitPencil.lean](source/Rigidity/OrbitPencil.lean).

## Constructing the stress

[FaceOrder.lean](source/Rigidity/FaceOrder.lean) indexes a polar face by the original vertex labels $S$ on which the supporting form takes value one. The empty label set indexes the whole polar. Adding one rank to $S$ takes us to a facet of the polar face. Write $n$ for its dimension before the step, $b_i$ for the unit outward conormal of the facet $i$, and $h_i>0$ for its height from the chosen relative interior point $x_S$.

The proof needs only a volume recursion and a first moment recursion. Writing $m_S$ and $c_S$ for the resulting weights and centres, start with $m_S=1$, $c_S=x_S$ at a point and use

$$
n m_S=\sum_i m_i h_i,\qquad
(n+1)m_S c_S=m_S x_S+\sum_i m_i h_i c_i.
$$

Each codimension-two face has two incident facets. Reversing their order reverses the oriented orthonormal frame of the two steps. The resulting cancellation proves both $\sum_i m_i b_i=0$ and $\sum_i m_i(b_i\cdot v)c_i=m_S v$ for tangent $v$. See [PolarDivergence.lean](source/Rigidity/PolarDivergence.lean).

If $U$ is the intersection of facets $i,j$, let $C_{ij}=b_i\cdot b_j$ and $S_{ij}=\sqrt{1-C_{ij}^2}$. The restriction of support numbers and the form on those numbers are

$$
(R_i x)_U=\frac{x_j-C_{ij}x_i}{S_{ij}},
\qquad
(Hx)_i=\sum_{U\subset i}m_U(R_i x)_U.
$$

At the whole polar $p_i=b_i/h_i$ and $M=\operatorname{diag}(h)H\operatorname{diag}(h)$. [FaceLabels.lean](source/Rigidity/FaceLabels.lean) and [BaseCertificate.lean](source/Rigidity/BaseCertificate.lean) transfer the resulting stress to the original framework.

For the radial identity, the values $h_i z_i$ agree with $b_i\cdot y_T$ for all vertices of a rank-three face $T$. Choosing one such representative $y_T$ for every $T$ gives virtual weights $\sum_{T\succ U}m_T b_{UT}\cdot y_T$ in place of $m_U$. The same cancellation of pairs of flags shows that the resulting matrix is an equilibrium stress and its row sums are $(d-2)Mz$. Applying the edge work identity to this second stress gives the desired vanishing.

The angular identity is where the first moments enter. Put $X_i=h_i w_i$ and form the vector restriction $D=(X_j-C_{ij} X_i)/S_{ij}$. If $b_{iU}$ is the next conormal, then

$$
D+(b_{iU}\cdot X_i)b_i
$$

is tangent to the polar face indexed by $U$. The corrections sum to zero by balance. The first moment identity can now be applied at $U$. It changes the work pairing into a sum over three-step flags, and compatibility at the vertices of each polar face passes to its centre by [MomentData.lean](source/Rigidity/MomentData.lean). Reversing the successive pairs of steps cancels the sum. [ConeRestriction.lean](source/Rigidity/ConeRestriction.lean) checks tangency and [AngularWork.lean](source/Rigidity/AngularWork.lean) carries out the cancellations.

## Why the form has the required sign

For a polygon we first subtract an affine function matching the data at one vertex and at the endpoints of the face hit by the opposite ray. A linear coordinate $l$ vanishing on that line gives a null vector. Writing the remaining data as $l_i f_i$, their energy is

$$
-\frac12\sum_{i,j} w_{ij}l_i l_j(f_i-f_j)^2,
$$

where the sum uses both orientations of each edge and $w_{ij}>0$. At a zero of $l$ the remaining data vanish and we take $f_i=0$. Every edge across which $l$ changes sign has both endpoint values zero after the subtraction. The sum is therefore nonpositive. On data of weighted mean zero, subtracting a constant can only increase the energy. A null vector is determined by its values at two adjacent vertices, giving the equality case. See [GraphSquares.lean](source/Rigidity/GraphSquares.lean) and [PolygonSign.lean](source/Rigidity/PolygonSign.lean).

In higher dimension write $Q(x)=x^T Hx$ and $Q_i$ for the form on facet $i$. The key comparison is

$$
\sum_i h_i Q_i(R_i x)-(n-2)Q(x)\ \ge\ 0.
$$

[PolarComparison.lean](source/Rigidity/PolarComparison.lean) groups the left side by rank-three intervals. Each interval gives a polygon in the normalised coordinates $b_i/h_i$. At each vertex, interpolate $x_i/h_i$ by an affine function through the vertex and its two neighbours, and evaluate that function at the vertex average of the polygon. These values $y_i$ satisfy $A f=\operatorname{diag}(r)y$, where $f_i=x_i/h_i$, $A$ is the centred polygon stress and $r_i$ are its positive row sums. The contribution of the polygon, up to a positive weight, is

$$
\sum_i r_i y_i^2-f^TA f.
$$

[SectionDefect.lean](source/Rigidity/SectionDefect.lean) proves this identity and applies the polygon bound. Equality forces the data on that polygon to be affine. This is the step that accommodates faces with more than three vertices.

The induction hypothesis bounds the restricted forms from above. Combined with the comparison, it gives

$
Q(x)\le \sum_i \frac{h_i (Hx)_i^2}{(Hh)_i}.
$

After normalising by the positive row sums of $\operatorname{diag}(h)H\operatorname{diag}(h)$, this becomes $\langle Tx,x\rangle\le\langle Tx,Tx\rangle$ for a symmetric operator $T$. A positive eigenvalue is therefore at least one. The edge square identity makes one the largest eigenvalue, simple by connectedness. This proves nonpositivity in the complementary directions. In the equality case the local linear representatives agree across each edge by the polygon equality just proved, and connectedness gives one linear representative on the whole link. See [GraphSpectrum.lean](source/Rigidity/GraphSpectrum.lean), [LinkInduction.lean](source/Rigidity/LinkInduction.lean) and [LinkKernel.lean](source/Rigidity/LinkKernel.lean).

## Returning to convex realisations

[OrbitPolynomial.lean](source/Rigidity/OrbitPolynomial.lean) clears the denominators of the transformed vertices and uses the adjugate for supporting forms. At the projective witness, [RankLocus.lean](source/Rigidity/RankLocus.lean) chooses a right inverse of the constraint operator restricted in codomain to its image, and a projection onto that image. Keeping these maps fixed gives a square compression of the operator whose determinant is one at the witness. Nonvanishing of that determinant preserves the rank lower bound throughout the admissible region. [ProjectiveOpen.lean](source/Rigidity/ProjectiveOpen.lean) takes a nonzero homogeneous part of the polynomial. Wherever this part is nonzero there is a positive rescaling at which the original polynomial is nonzero, and the image is unchanged.

Rigid admissible images approximate every convex realisation in both the vertex and unit-normal coordinates. The rigid convex locus consequently has the same real Zariski closure as the convex locus. [ComponentDensity.lean](source/Rigidity/ComponentDensity.lean) proves density on each irreducible component. The same determinant construction at one such rigid point gives the upper bound on nullity on a principal open, and the lower bound extends from all convex realisations by polynomial vanishing. [ComponentOpen.lean](source/Rigidity/ComponentOpen.lean) makes both density conclusions explicit.
