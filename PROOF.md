# Persistent liminal burning on the hypercube with up to n choices

**Result.** For every integer $n\ge160$ and every $2\le k\le n$, the persistent liminal burning number of the $n$-cube is $n-1$. The statement includes the diagonal $k=n$.

[Lean formalization](Hypercube.lean) · [Verification instructions](VERIFICATION.md)

## Scope

Bonato, Marbach, Marcoux and Mishura asked for stronger bounds on the hypercube in [Section 6](https://arxiv.org/pdf/2505.10727#page=26) of *Between burning and cooling: liminal burning on graphs*, [Discrete Mathematics 349 (2026), 115198](https://doi.org/10.1016/j.disc.2026.115198). Their conjecture following Corollary 7 concerns each fixed capacity. The case $k=1$ is exceptional by their Theorem 3. [The Omega Institute](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.html) already reported a Lean solution for $k\ge2$ and $n\ge4k+5$. The range proved here goes beyond that bound when $n\ge160$ and $(n-5)/4<k\le n$. We make no priority claim. The optimal threshold and the values at all higher capacities remain separate questions.

**Rules used.** The hypercube consists of subsets of $\{0,\ldots,n-1\}$ with Hamming distance. Each round begins with propagation from earlier sources. The Saboteur reveals $k$ fresh unburned vertices, or all that remain if fewer are available. The Arsonist burns any revealed unburned vertex. A reveal persists. This last point matters because the introductory wording in the [paper](https://arxiv.org/pdf/2505.10727#page=2) can be read more narrowly. The persistence convention agrees with the arguments for [Theorems 10 and 11](https://arxiv.org/pdf/2505.10727#page=8).

Translate the first source to the empty set by symmetric difference. The distance is unchanged. A later vertex $Y$ is legal just before the round-$j$ ignition exactly when $d(X,Y)>j-i$ for each earlier source $X$ from round $i$. The identity $d(X,Y)=|Y|-|X|+2|X\setminus Y|$ gives the Lean predicate `Far`. The predicate `Lives n k r` expresses a Saboteur strategy that leaves a vertex unburned at the end of round $r$. The conjunction of survival through $n-2$ and impossibility of survival through $n-1$ gives the stated value by finite perfect-information play.

## The lower bound

**Opening.** Reveal $k$ singletons. If the Arsonist chooses $\{j\}$, the other revealed vertices become pairs containing $j$ after translation. Offer $k$ fresh pairs avoiding $j$. There are at least $n$ such pairs. For example, after relabeling $j$ as zero, take the $n-2$ pairs $\{1,t\}$ for $2\le t<n$ and the two pairs $\{2,3\},\{2,4\}$. Whether the Arsonist chooses an old or a new vertex, the second source has size two. At this point relabel it as $\{0,1\}$. By round three all other pairs have burned by propagation from the origin.

**Middle ranks.** For each $3\le i\le n-3$ construct $n$ choices of size $i$ so that no earlier choice is contained in a later one. For $i\le\lfloor n/2\rfloor$ and $0\le j<n$, use the labels $a_j=2+\lfloor j/6\rfloor$ and $c_i=33+\lfloor n/6\rfloor+\lfloor i/4\rfloor$, together with

$$
b_{ij}=3+\lfloor n/6\rfloor+5(j\bmod 6)+
\begin{cases}4&i=3,\\ i\bmod4&i\ge4.\end{cases}
$$

At rank three take $\{0,a_j,b_{ij}\}$. For $4\le i\le\lfloor n/2\rfloor$ add $c_i$ and the first $i-4$ coordinates starting at $\lfloor n/2\rfloor$. The three label ranges are disjoint and lie strictly between coordinate 1 and the padding. Writing $n=160+s$, the terms $\lfloor n/6\rfloor$ and $\lfloor n/8\rfloor$ together grow by at most $\lfloor(s+4)/6\rfloor+\lfloor s/8\rfloor\le\lfloor s/2\rfloor$ (check $s=0,1,2,3$ separately). Thus $33+\lfloor n/6\rfloor+\lfloor n/8\rfloor<\lfloor n/2\rfloor$ for $n\ge160$. The first two labels determine the index $j$ and distinguish rank three. For the other ranks, the last two labels determine $i$. Containment therefore forces identical choices.

Above the midpoint take complements of the choices of size $n-i$. Complementation reverses containment. Coordinate zero separates the two halves, and every choice misses either zero or one, so it also avoids containing the translated second source.

Reveal any $k$ of the prescribed vertices in each round. For source size $i$ and later choice size $r$, noncontainment gives distance at least $r-i+2$. All offers are fresh and unburned when required. By the next round the unused choices at the previous rank have burned from the origin. This proves the strategy against every legal reply.

**Last offer.** At round $n-2$ all $n$ vertices of weight $n-1$ are still unburned since every earlier source has size at most its round index. Reveal $k$ of them. The full set is still unburned after this ignition (its distance from each earlier source at time $i$ is at least $n-i$, and it differs from the last ignition), so the game takes at least $n-1$ rounds.

## The upper bound

This part works for $n\ge7$ and $k\ge2$. Suppose the Saboteur could keep a vertex unburned through round $n-1$. Fix any consistent play through round $n-3$ with the first source at the origin. In the final round, just before ignition, there must be at least two unburned vertices. Otherwise the last remaining vertex must burn, since a shortage forces all fresh vertices to be revealed.

There must be two distinct possible Arsonist replies at round $n-2$ that admit such final pairs. With a full menu this follows from $k\ge2$. In the shortage case choose a legal reply and consider one of its would-be survivors. It is distinct from the reply, was already unburned before that reply, and is itself eligible because all remaining fresh vertices have been revealed. The strategy has to handle this second reply as well.

**One extra coordinate.** A source at round $i\ge2$ has size at least $i$ by propagation from the origin. If it permits a survivor just before round $n-1$, its size is at most $i+1$. Indeed such a survivor has size at least $n-1$ and the distance to it is at most $n+1-|X_i|$. Add a single shared auxiliary coordinate to sources of size $i$, keeping sources of size $i+1$ unchanged. Here and below we lift only rounds $i\ge2$. The resulting sets $A_i$ have size $i+1$. This operation also applies to the potential final vertices.

An earlier lifted source cannot be contained in a later legal lifted vertex. Containment would imply containment in the original coordinates and an increase of at most the number of intervening rounds, contradicting the strict distance bound. Consequently each possible final vertex is missing precisely one coordinate in the enlarged universe, and that coordinate belongs to every earlier lifted source. The missing coordinate uniquely identifies the vertex, since deleting the auxiliary coordinate recovers the original set.

Write $A,B,C$ for the lifts of the sources at rounds two, three and four. They have sizes three, four and five. At most two potential survivor coordinates can occur, since $A\not\subseteq B$. Thus the two penultimate replies must preserve the same two coordinates $u,v$ in $A\cap B\cap C$.

**Packing obstruction.** Each penultimate reply misses a pair of coordinates that avoids $u,v$ and meets each of $A,B,C$. Since $A$ has size three, this pair must contain its third element $t$. Neither $B$ nor $C$ contains $t$, by noncontainment. The remaining element of the missing pair must belong to $(B\cap C)\setminus\{u,v\}$. There is at most one such element since $|B|=4$ and $B\not\subseteq C$. The two replies therefore coincide, a contradiction. Together the bounds give the claimed value.
