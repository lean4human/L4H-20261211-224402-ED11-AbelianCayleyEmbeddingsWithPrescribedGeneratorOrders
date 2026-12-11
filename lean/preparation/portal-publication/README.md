# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Prescribed generator orders for induced abelian Cayley embeddings

## Original statement

    Rigobert Fokam Souop and Laurent Bitjoka ask in Problem 4 when a given edge partition with prescribed generator orders is the generator partition of an induced embedding into an abelian Cayley graph.
    
    The criterion uses any root $r\in V$ and any rooted walks $p_v$ from $r$ to the vertices $v$. Put $P=\prod_{i\in I}\mathbb Z/m_i\mathbb Z$ and let $e_i$ be the unit vector in coordinate $i$. For an orientation of the edges, assign to each ordered adjacent pair $(u,v)$ the step $a_{uv}=e_i$ along the orientation and $a_{uv}=-e_i$ against it when $uv\in E_i$. Let $x_v$ be the sum of these steps along $p_v$ and form
    $$Q=P\big/\left\langle x_v-x_u-a_{uv}: (u,v)\text{ is an ordered adjacent pair}\right\rangle.$$
    An induced embedding realizing the prescribed partition and orders exists if and only if some orientation gives a quotient in which every $\bar e_i$ has order exactly $m_i$, the classes $\{\bar e_i,-\bar e_i\}$ are pairwise distinct, the labels $\bar x_v$ are pairwise distinct, and $\bar x_v-\bar x_u\notin\{\bar e_i,-\bar e_i\}$ for every distinct nonadjacent pair $u,v$ and every $i\in I$. The bars denote images in $Q$.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs, arXiv:2611.38617v1, 28 November 2026. DOI 10.48550/arXiv.2611.38617. Section Eight poses Problem Four as an open problem. Section Two gives the graph conventions and defines induced embeddings and generator partitions.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite connected simple graph with $|V|\ge 2$. The edge set $E$ is partitioned into nonempty parts $(E_i)_{i\in I}$ that are matchings or have maximum degree at most two as spanning subgraphs of $G$. Each part has a prescribed integer order $m_i\ge 2$.
    
    A realization uses a finite additive abelian group $\Gamma$, a connection set $S=-S\subseteq\Gamma\setminus\{0\}$, and an injection $\lambda:V\to\Gamma$ satisfying $uv\in E$ if and only if $\lambda(u)-\lambda(v)\in S$ for distinct vertices $u,v$. Each part $E_i$ must equal $\{uv\in E:\lambda(u)-\lambda(v)\in\{s_i,-s_i\}\}$ for a representative $s_i\in S$ of order $m_i$. The inverse classes $\{s_i,-s_i\}$ are pairwise distinct. One may take $S=\bigcup_{i\in I}\{s_i,-s_i\}$ by retaining exactly the classes used by edges. An order-two class is a singleton and can realize only a matching.
