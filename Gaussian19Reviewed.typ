#set document(title:"The Gaussian Fermat equation at exponent 19")
#let teal=rgb("#096764")
#set page(paper:"us-letter",margin:(x:0.88in,y:0.86in),header:text(9pt,fill:teal)[NUMBER THEORY    /    RESEARCH DRAFT    •    FOR INDEPENDENT REVIEW],footer:context [Gaussian Fermat equation   /   19 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(size:11.3pt,fill:rgb("#182638"))
#set par(leading:0.62em)
#show heading: set text(fill:teal,size:15pt)
#text(size:22pt,weight:"bold")[The Gaussian Fermat equation at exponent 19]
#block(fill:rgb("#edf6f4"),inset:11pt,width:100%)[
*Proposed theorem.* For $a,b,c in ZZ[i]$ and $n>=1$,
$ a^(19n)+b^(19n)=c^(19n) quad ==> quad a b c=0. $
]
*Idea.* An auxiliary prime forces 19 to divide one base. A class group argument then makes a particular ratio a global 19th power. Extracting a root gives a new solution of the same $S$-unit equation with strictly larger valuation, contradicting finiteness.

This draft makes no claim of priority. The number-field argument is given on paper. Section 6 identifies the parts checked in Lean.

= 1. The auxiliary prime 1217
Assume first that $n=1$ and all bases are nonzero. Put $x=a,y=b,z=-c$, so $x^19+y^19+z^19=0$. Divide out the common Gaussian gcd. A prime dividing two entries divides the third, so the resulting triple is pairwise coprime.

Let $q=1217=64 dot 19+1$. Trial division verifies primality. Since $q equiv 1 mod 4$, fix one Gaussian prime above $q$ and use its residue field $FF_q$ throughout this section. Its nonzero 19th powers form the subgroup $H$ of order 64, precisely the roots of $X^64=1$. Direct computation gives
$ H inter (1+H)=emptyset, quad 19^64 equiv 76 mod q. $
If no entry vanishes on reduction, dividing by the negative of one of the powers gives two elements of $H$ summing to 1, impossible since $-1 in H$. Exactly one entry vanishes. Permute the triple so this is $z$.

Suppose $19$ divides no base. For any pair $u,v$ the factors $u+v$ and $F(u,v)$ of $u^19+v^19$ are coprime, where $F$ is the polynomial quotient by $u+v$. To see this, let $w$ be the third entry. A common Gaussian prime divides $-w^19$ and hence $w$. It cannot divide $v$ by coprimality. Reducing $F(u,v)$ at this prime gives $F(-v,v)=19v^18$, so the prime divides 19. This is impossible since 19 is prime in $ZZ[i]$ ($19 equiv 3 mod 4$) and divides no base by assumption. Unique factorization makes both factors 19th powers up to units. Raising to 19 permutes the four units since $gcd(19,4)=1$.

Reducing $x+z,y+z$ shows $x,y in H$ modulo our chosen prime. If $x+y$ were nonzero, it too would belong to $H$, contradicting the consecutive-residue test after division by $y$. Hence $x=-y$ on reduction. Now $F(x,y)=19y^18$ belongs to $H$, forcing $19 in H$, a contradiction.

Thus exactly one base is divisible by 19. Make a second, independent permutation to call that base $z$. We no longer need $z$ to vanish modulo the prime over 1217.

#pagebreak()
= 2. Two class-number tests
Let $xi$ be a primitive 76th root, $zeta=xi^4$, $i=xi^19$, and set
$ M=QQ(xi), quad B=QQ(zeta), quad A=QQ(xi+xi^(-1)), $
$ K=QQ(zeta+zeta^(-1)), quad L=K(i). $
Here $M=B(i)$ has degree 36, $A$ is its maximal real subfield of degree 18 and $L$ also has degree 18. We need $19$ to divide neither $h(B)$ nor $h(A)$. We do not require this of $h(M)$ or $h(L)$.

*The field B.* By Kummer’s regularity criterion [1], it suffices to test the reduced numerators of $B_2,B_4,dots,B_16$. In order these are
$ 1,-1,1,-1,5,-691,7,-3617. $
None vanishes modulo 19. The script computes the fractions by the ordinary Bernoulli recurrence with $B_0=1$ and $B_1=-1/2$.

*The field A.* Write $E$ for the units of $A$. In the notation of [2], let $C=C_M^+$ be the subgroup of cyclotomic units of $M$ lying in $A$. For conductor $76=2^2 dot 19$ there are $g=2$ distinct prime divisors. The exponent $2^(g-2)+1-g$ is zero, so Sinnott’s formula [2, Theorem 4.3.4] gives $[E:C]=h(A)$. Dirichlet’s unit theorem gives dimension 17 for $E/E^19$ over $FF_19$, since the only real roots of unity are $plus.minus 1$.

Set $J={1,3,5,7,9,11,13,15,17,21,23,25,27,29,31,33,35}$. For $a in J$,
$ u_a=(1-xi^a)(1-xi^(-a))=2-xi^a-xi^(-a) $
is a real circular unit. Indeed $Phi_76(1)=1$ since 76 has two prime factors, and the displayed products lie in the real part of the circular unit group.

For $b in J$ reduce at $xi mapsto 4^b$ modulo 1217. These are valid evaluations since 4 has order 76. Map a unit $u$ to the unique $j in FF_19$ for which its reduced 64th power equals $(4^4)^j$. Each map is additive on products and kills 19th powers. Together they define a linear map $E/E^19 -> FF_19^17$. Form $T$ with the images of the $u_a$ as columns, ordering both indices as in $J$.
$ det T equiv 17 mod 19. $
The Python program computes this determinant and Lean checks the entries and a right inverse. Thus the images are independent. Their 17 preimages form a basis in dimension 17, so $E=C E^19$. On the finite group $E/C$, powering by 19 is surjective, hence injective. This proves $19$ does not divide $h(A)$.

#pagebreak()
= 3. A power criterion in the intermediate field
*Lemma.* Suppose $r in L^times$ has all finite valuations divisible by 19 and is a local 19th power at every prime of $L$ over 19. Then $r in (L^times)^19$.

*Proof.* Let $c_0$ denote complex conjugation on $M$, and let $tau$ fix $zeta$ and negate $i$. These commuting involutions have fixed fields $A$ and $B$ respectively. Their product $sigma$ inverts $zeta$ and fixes $i$, with fixed field $L$.

Write $D$ for the 19-primary subgroup of the ideal class group of $M$. For any $d in D$, the norm to $A$ is trivial by Section 2. Extending that norm back up gives $d c_0(d)=1$. The norm to $B$ gives $d tau(d)=1$ in exactly the same way. Thus $sigma$ acts trivially on $D$. This uses the norm-extension identity on ideals, including ramified primes.

Suppose $r$ is not a 19th power in $M$. The extension $N=M(beta)$ with $beta^19=r$ is cyclic of degree 19: all roots are $zeta^j beta$, so its Galois group embeds nontrivially in the group of 19th roots of unity.

It is unramified everywhere. At primes over 19 the local hypothesis gives splitting. Elsewhere the valuations remain multiples of 19 under extension to $M$. Locally divide out a 19th power of a uniformizer, leaving a unit $u$. The reduction of $X^19-u$ is separable. Its roots lift by Hensel’s lemma over an unramified extension containing the residue roots. There are no real places.

By reciprocity for the trivial modulus [3, Chapter V, Theorem 3.5 and Example 3.9], the Artin map $phi: "Cl"(M) -> G="Gal"(N/M)$ is surjective. Since $G$ has order 19, every class of order prime to 19 maps to the identity, so $phi(D)=G$. As $sigma(r)=r$, the irreducible polynomial $X^19-r$ allows a lift $s$ of $sigma$ to $N$ fixing $beta$.

*Compatibility.* Transporting a prime by $s$ conjugates its Frobenius by $s$: the residue field size is unchanged and the residue power maps commute with transport. Multiplying over prime ideals yields
$ phi(sigma d)=s phi(d) s^(-1). $
The left side equals $phi(d)$ for every $d in D$. Surjectivity on $D$ forces $s$ to centralize $G$.

But if $g(beta)=zeta beta$, then $s g s^(-1)(beta)=zeta^(-1) beta$, so $s g s^(-1)=g^(-1)$. This contradicts the odd order of $G$. Thus $r=alpha^19$ in $M$. Taking the norm to $L$ yields $r^2=N_(M/L)(alpha)^19$, so
$ r=(N_(M/L)(alpha)^10 / r)^19. $
This proves the lemma. #h(1fr) $square$

#pagebreak()
= 4. Constructing the iteration
In $K$, 19 is totally ramified of index 9. Adjoining $i$ gives an unramified quadratic extension locally, because $X^2+1$ is irreducible modulo 19. Thus $L$ has one prime $P$ over 19. Normalize $v=v_P$ by $v(19)=9$. For $1<=j<=9$ put
$ delta_j=2-zeta^j-zeta^(-j). $
Each $delta_j$ and each difference $delta_j-delta_k$ for $j!=k$ has valuation one and is a unit away from $P$. In $B$ they factor up to units as products of two terms $1-zeta^h$ with $h$ nonzero modulo 19 (use $j+k,j-k$ for the difference). The valuation in $B$ is two, and the index from $K$ to $B$ is two.

Fix the finite set $S$ consisting of $P$, primes supporting $x y z$ in $L$, and all infinite places. Call $t in L$ admissible if
+ $t$ and $t^19+1$ are nonzero $S$-units;
+ all finite valuations of $t^19+1$ are multiples of 19;
+ $v(t)=0$ and $m=v(t^19+1)>=171$.

Initially $t=x/y$ works since $t^19+1=-(z/y)^19$ and $v(z)>=9$.

For any admissible $t$ define
$ g_j=(t+zeta^j)(t+zeta^(-j))=(t+1)^2-delta_j t, quad f_j=g_j/delta_j. $
All are nonzero in $L$ and $t^19+1=(t+1) product_(j=1)^9 g_j$. At $P$, reduction gives $t equiv -1$ by Frobenius. If $d=v(t+1)$, then $d>=1$ and $v(g_j)=1$, so $d=m-9$ and $v(f_j)=0$. For $r=f_2/f_1$,
$ 1-r=(t+1)^2 (1/delta_1-1/delta_2)/f_1. $
The reciprocal difference has numerator $delta_2-delta_1$ of valuation 1 and denominator $delta_1 delta_2$ of valuation 2. It has valuation $-1$ at $P$ and zero at every other finite prime. Hence
$ v(1-r)=2d-1=2m-19 >=323. $
 Since $323>2v(19)=18$, Hensel’s lemma at 1 for $X^19-r$ gives a local 19th root.

At a finite prime away from $P$ where $t$ is a unit, no two factors of the displayed product can vanish together: $g_j-g_k=(delta_k-delta_j)t$ is a unit and $g_j(-1)=delta_j$. Thus every factor valuation is divisible by 19. Where $t$ has positive valuation all $f_j$ are units; where negative all have valuation twice that of $t$. Hence all valuations of $r$ are multiples of 19. Section 3 gives $r in (L^times)^19$.

#pagebreak()
= 5. Preservation, finiteness and multiples
Choose $t'$ in $L$ with $(t')^19=-r$, using oddness. Outside $S$, the input $t$ is a unit, all the factors are integral and their product is a unit, so each factor is a unit. Thus $t'$ is an $S$-unit. Moreover
$ 1+(t')^19=(t+1)^2 (1/delta_1-1/delta_2)/f_1 != 0. $
This too is a unit outside $S$. For a finite valuation $w$ away from $P$ its valuation is $2w(t+1)-w(f_1)$. If $w(t)=0$, both terms are multiples of 19 by Section 4. If $w(t)>0$, both are zero. If $w(t)<0$, then $w(t+1)=w(t)$ and $w(f_1)=2w(t)$, so they cancel. At $P$ we have $v(t')=0$ and
$ m'=v(1+(t')^19)=2m-19. $
This is a multiple of 19 and is strictly larger than $m$. Hence the new input is admissible for the same field and set of places.

*Maximum argument.* Fix the same $L$ and $S$ for all successors. Let
$ V={v(1+t^19) : t " admissible"}. $
The initial triple makes $V$ nonempty. Every value comes from the second coordinate of an $S$-unit pair $(-t^19,1+t^19)$ with sum 1. The Siegel–Mahler theorem [4, slide 2] makes the set of pairs finite, hence $V$ finite. An input attaining its maximum $m$ has an admissible successor with valuation $2m-19>m$, a contradiction. No injectivity is needed. Equivalently, iteration would give $m_j=19+2^j(m_0-19)$.

For any positive integer $n$, apply this exponent-19 conclusion to $a^n,b^n,c^n$. Their 19th powers are the required $19n$th powers, and none can vanish unless a base does. #h(1fr) $square$

= 6. Computation and the Lean hypothesis
Both Python scripts ran with assertions enabled. `verify19.py` checked the residue and Bernoulli tests, computed the determinant modulo 19 and checked all 289 entries of the inverse product. `audit19.py` used SymPy 1.14.0 to check the polynomial gcd, Bernoulli values and the exact determinant $1623525673557073640956 equiv 17 mod 19$.

Lean 4.24.0 accepted `Gaussian19.lean`. It checks selected finite tests, the matrix entries and a right inverse, the abstract iteration contradiction and the reduction to multiples. Those finite certificates are separate from `paper19`.

*What remains outside Lean.* Enumerating $V$ above gives the finite list required by `FieldBridge`. The construction of that list from a hypothetical counterexample is assumed in `paper19`. In fact `bridge_iff_base` proves that `FieldBridge` is equivalent to `Holds 19`. One direction uses the iteration contradiction. Conversely, if there is no nonzero triple, the implication about such triples holds vacuously. The written field argument bears the burden of establishing the base case.

#pagebreak()
= References and reproduction
#set text(size:11pt)
[1] L. C. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., Springer, 1997, Chapters 4–5 (regular primes and Bernoulli numbers).

[2] R. Sharifi, #link("https://math.ucla.edu/~sharifi/notes/iwasawa-ch04.html")[#text(fill:teal)[_Iwasawa Theory_]], Theorem 4.3.4 (Sinnott’s circular unit index formula).

[3] J. S. Milne, #link("https://www.jmilne.org/math/CourseNotes/CFT.pdf")[#text(fill:teal)[_Class Field Theory_]], version 4.03, 6 August 2020, Chapter V, Theorem 3.5 (reciprocity law), p. 158, and Example 3.9 (Hilbert class field), p. 159.

[4] Dan Abramovich, #link("https://www.math.brown.edu/dabramov/MA/s1516/254/MA254-Siegel.pdf")[#text(fill:teal)[_The S-unit equation and Siegel’s Theorem_]], Brown University MA 254, 20 March 2016, slide 2 of 7 (Siegel–Mahler theorem).

= Reproducing the checks
Run the following from the extracted directory using Python 3.9 or newer with assertions enabled, SymPy 1.14.0 for audit19.py, and Lean 4.24.0. The Lean file uses only the standard library.
#block(fill:rgb("#edf6f4"),inset:11pt,width:100%)[
```sh
python verify19.py
python audit19.py
lean Gaussian19.lean
```
]
Compare with `verify.log`, `audit.log` and `lean.log`. The following table distinguishes what each check establishes.

#table(columns:(1fr,1.5fr),inset:6pt,stroke:0.4pt+rgb("#b8cccc"),
[Check],[Expected result],
[Auxiliary prime],[64 nonzero powers, no consecutive pair, $19^64 equiv 76$],
[Ordinary regularity],[Eight reduced numerators prime to 19],
[Matrix certificate],[Determinant 17 modulo 19 and a right inverse],
[`family_iff`],[Exponent 19 is equivalent to all its positive multiples],
[`bridge_iff_base`],[The external hypothesis is equivalent to the base case],
[`paper19`],[Product zero, conditional on `FieldBridge`])
The initial review inspected the Lean source. The revised file was subsequently run with the additional equivalence theorem. Its final `#check` displays that equivalence. The earlier `#check Gaussian19.paper19` displays the assumption explicitly.
