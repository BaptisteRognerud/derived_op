from sage.all import Permutations, Poset


#####
# The Latimer-MacDuffee Theorem
#####
def similar(M,N,certif=True):
    """
    M and N are two matrices with entries in ZZ. 
    assume M and N have the same characteristic polynomial and that it is
    1) Irreducible
    2) disc(f) = disc(Q[X]/(f))
    
    Then return if M and N are similar in M_n(ZZ). 
    """
    if not all(x in ZZ for x in M.list()):
        raise ValueError("M must have integer entries.")
    f = M.characteristic_polynomial()
    if not f==N.characteristic_polynomial():
        return False
    if not f.is_irreducible():
            raise ValueError("M must have an irreducible characteristic polynomial")
    K = NumberField(f, 'a')
    a = K.gen()
    if not f.discriminant()==K.discriminant():
            raise ValueError("Z[alpha] is not the ring of integers of Q[alpha]")
    G = K.class_group(proof=certif)
    def matrix_to_ideal(M):
        """
        construct the ideal associated to M and v=(1,0,...,0)
        """
        if not all(x in ZZ for x in M.list()):
            raise ValueError("M must have integer entries.")
        n = len(M[0])
        v = vector(QQ,[1]+[0]*(n-1))
        B = Matrix([(M**k)*v for k in range(n)]).transpose()
        Binv = B**(-1)
        gens = []
        for i in range(n):
            coord = Binv.column(i)
            gens.append(sum(coord[k]*a**k for k in range(n)))
        return K.ideal(gens)
    return G(matrix_to_ideal(M))==G(matrix_to_ideal(N))

####
# The posets of the article
####
def example1():
    P = Poset({0:{3},1:{4,5,6},2:{5,6},3:{4,5,6},4:{7},5:{7}})
    C = P.coxeter_transformation()
    return similar(C,C**(-1))
def example2():
    rel=[[3, 4], [3, 5], [0, 1], [0, 2], [1, 7], [2, 4], [2, 5], [5, 6], [6, 7]]
    J = Poset((range(8),rel))
    P = J.order_ideals_lattice().relabel()
    C = P.coxeter_transformation()
    return similar(C,C**(-1))
####
# A small list of functions to deal with Nakayama algebras in sage.
####
def dyck_to_nakayama(x):
    """
    x is a Dyckword, return the associated Nakayama algebra as a QPA algebra. 
    Requires the gap package QPA.
    """
    libgap.eval('LoadPackage("QPA")')
    calc = [i+2 for i in x.to_area_sequence()]
    calc.reverse()
    z=libgap(3)
    k = libgap(GF(3))
    s = libgap(calc+[1])
    A = s.NakayamaAlgebra(k)
    return A
def kupish_to_dyck(s):
    """
    return the dyck path associated to the Nakayama algebra with kupish sequence s
    """
    c= [s[i]-2 for i in range(len(s)-1)]
    c.reverse()
    D = DyckWord(area_sequence=c)
    return D
def dyck_to_kupish(d):
    calc = [i+2 for i in d.to_area_sequence()]
    calc.reverse()
    calc = calc+[1]
    return calc

def independent_relations(c):
    """Genuinely independent minimal relations (i, r_i): filters out any
    (i, r_i) implied by another relation (j, r_j) with i<j<r_i and r_j<=r_i,
    since p(i,r_i) = p(i,j)*p(j,r_i) is then automatically zero."""
    n = len(c)
    r = {i: i + c[i-1] for i in range(1, n+1) if i + c[i-1] <= n}
    return {i: ri for i, ri in r.items()
            if not any(i < j < ri and r.get(j, 10**9) <= ri for j in r)}
def kupish_to_relations(c):
    """Kupisch series -> minimal (independent) relations, as (start, end) tuples."""
    n = len(c)
    r = [i + c[i-1] for i in range(1, n+1)]
    relations = set()
    for i in range(1, n+1):
        ri = r[i-1]
        if ri > n:
            continue
        r_next = r[i] if i < n else n + 1
        if ri < r_next:
            relations.add((i, ri))
    return relations
def dyck_to_cartan(d):
    """Cartan matrix C of the Nakayama algebra associated to Dyck path d.
    C[i][j] = dim Hom(P_{j+1}, P_{i+1}) = 1 iff j+1 <= i+1 <= r_{j+1}-1."""
    c = dyck_to_kupish(d)
    n = len(c)
    r = [i + c[i-1] for i in range(1, n+1)]
    C = matrix(ZZ, n, n)
    for j in range(1, n+1):
        for i in range(j, min(r[j-1]-1, n)+1):
            C[i-1, j-1] = 1
    return C
def dyck_to_coxeter_matrix(d):
    """Coxeter matrix Phi = -C^{-T} C of the Nakayama algebra associated to d."""
    C = dyck_to_cartan(d)
    return -C.inverse().transpose() * C
def dyck_to_coxeter_polynomial(d):
    """
    return the coxeter polynomial of the Nakayama algebra associated to d.
    """
    return dyck_to_coxeter_matrix(d).characteristic_polynomial()
def relations_to_kupish(n, relations):
    """(n, relation set) -> Kupisch series. Robust to redundant/overlapping input."""
    c = []
    for i in range(1, n+1):
        candidates = [w for (j, w) in relations if j >= i]
        r_i = min(candidates) if candidates else n + 1
        c.append(r_i - i)
    return c
def relations_to_dyck(n,relations):
    return kupish_to_dyck(relations_to_kupish(n,relations))
def kupish_from_relations(indep, n):
    c = [0]*n
    for i in range(n, 0, -1):
        c[i-1] = (indep[i] - i) if i in indep else min(n-i+1, c[i]+1 if i<n else n-i+1)
    return c

def kupish_remove_length2(c):
    n = len(c)
    indep = independent_relations(c)
    indep2 = {i: ri for i, ri in indep.items() if ri - i != 2}
    return kupish_from_relations(indep2, n)
def dyck_remove_length2(d):
    """
    Given a Dyck path d, return the Dyck path of the algebra obtained
    by removing all length-two relations.
    """
    c = dyck_to_kupish(d)
    c2 = kupish_remove_length2(c)
    return kupish_to_dyck(c2)
def dyck_to_relations(d):
    """
    return the list of minimal relations of the Nakayama algebra associated to d.
    """
    return kupish_to_relations(dyck_to_kupish(d))
def list_left_mutations(d):
    """
    retourne la liste des relations (s,t) telles que il y a une relation qui commence en s-1 et pas de relation qui commence en t-1.
    """
    C = dyck_to_kupish(d)
    relations = kupish_to_relations(C)
    start = Set([x[0] for x in relations])
    res = []
    for r in relations:
        if r[0]!=1:
            if r[0]-1 in start and r[1]-1 not in start:
                res.append(r)
    return res
def list_right_mutations(d):
    """
    notion dualle: (s,t) avec une relation qui termine en t+1 et pas de relation qui se termine en s+1
    """
    C = dyck_to_kupish(d)
    relations = kupish_to_relations(C)
    target = Set([x[1] for x in relations])
    res = []
    for r in relations:
        if r[1]!=n:
            if r[1]+1 in target and r[0]+1 not in target:
                res.append(r)
    return res
def left_mutation(d,r):
    """
    d is a dyckword, r is in list mutations(d)
    return the dyck path obtained by applying Prop2.3 of arxiv 2310.08346
    """
    C = dyck_to_kupish(d)
    n = len(C)
    relations = kupish_to_relations(C)
    s = r[0]
    t = r[1]
    relm = []
    if t!= n:
        relm.append((s+1,t+1))
    for r in relations:
        if s<r[0] and r[0]<t:
            a = r[0]+1
        else:
            a = r[0]
        if s<r[1] and r[1]<t:
            b = r[1]+1
        else:
            b = r[1]
        relm.append((a,b))
    Cm = relations_to_kupish(n,relm)
    return kupish_to_dyck(Cm)
def right_mutation(d,r):
    """
    dualle de la fonction précédente. r est supposée admissible, pas de verif. 
    """
    C = dyck_to_kupish(d)
    n = len(C)
    relations = kupish_to_relations(C)
    s = r[0]
    t = r[1]
    relm = []
    if s!=1:
        relm.append((s-1,t-1))
    for r in relations:
        if s<r[0] and r[0]<t:
            a = r[0]-1
        else:
            a= r[0]
        if s<r[1] and r[1]<t:
            b = r[1]-1
        else:
            b = r[1]
        relm.append((a,b))
    Cm = relations_to_kupish(n,relm)
    return kupish_to_dyck(Cm)
def all_mutations(n):
    """
    return all the dyck paths obtained by iterative left or right mutations from d.
    """
    edges = set()
    for d in DyckWords(n):
        new = [d]
        termine = []
        while len(new)>0:
            dp = new.pop()
            termine.append(dp)
            left = list_left_mutations(dp)
            for v in left:
                calc = left_mutation(dp,v)
                edges.add(frozenset([dp,calc]))
                if calc not in new and calc not in termine:
                    new.append(calc)
            right = list_right_mutations(dp)
            for v in right:
                calc = right_mutation(dp,v)
                edges.add(frozenset([dp,calc]))
                if calc not in new and calc not in termine:
                    new.append(calc)
    G = Graph([DyckWords(n),[tuple(e) for e in edges]], format = 'vertices_and_edges', multiedges=False)
    return G
def cc_coxeter(n):
    """
    return one coxeter matrix of each connected component of the graph = all_mutations(n)
    goal use julia to check if they are pairwise not conjugated 
    """
    G = all_mutations(n)
    C = G.connected_components()
    M = [dyck_to_coxeter_matrix(x[0]) for x in C]
    return M
def all_mutations_rel(n):
    """
    Same as before, but I also add or remove relations of length 2.
    """
    edges = set()
    for d in DyckWords(n):
        new = [d]
        termine = []
        while len(new)>0:
            dp = new.pop()
            termine.append(dp)
            left = list_left_mutations(dp)
            for v in left:
                calc = left_mutation(dp,v)
                edges.add(frozenset([dp,calc]))
                if calc not in new and calc not in termine:
                    new.append(calc)
            right = list_right_mutations(dp)
            for v in right:
                calc = right_mutation(dp,v)
                edges.add(frozenset([dp,calc]))
                if calc not in new and calc not in termine:
                    new.append(calc)
        # now I remove all possible relations of length 2
        rel = dyck_to_relations(d)
        for x in rel:
            if x[1]-2==x[0]:
                rr = [y for y in rel if y!=x]
                calcd = relations_to_dyck(n+1,rr) # attention au décalage...
                edges.add(frozenset([d,calcd]))
    G = Graph([DyckWords(n),[tuple(e) for e in edges]], format = 'vertices_and_edges', multiedges=False)
    return G
def self_dual_cc(n):
    """
    return the list of connected components of the graph of mutations+rel of length 2 that contain a symmetric dyck path
    """
    G = all_mutations_rel(n)
    C = G.connected_components()
    r = []
    for M in C:
        boolM = False
        for d in M:
            if d.reverse() in M:
                boolM = True
                break
        r.append((M,boolM))
    return r
def bad_cc(n):
    r = self_dual_cc(n)
    rb = [x[0] for x in r if not x[1]]
    def which_comp(d):
        for i in range(len(rb)):
            B = rb[i]
            if d in B:
                return i
    for B in rb:
        print("----")
        targets = {d.reverse() for d in B}
        res = [which_comp(t) for t in targets]
        print(set(res))
    return rb
# On a besoin des relations de l'algèbre pour définir la notion de couple de sommets admissibles.
def admissible_vertices(d,strong=True):
    """
    return the admissible vertices of the Nakayama algebra A associated to d.
    Viewing d as the border of a tableaux: these are the cells that are below exactly one peak. 
    """
    c = dyck_to_kupish(d)
    n = len(c)
    r = [i+c[i] for i in range(n)]
    admissible = []
    if not strong:
        for a in range(n):
            for b in range(a,n):
                bool1 = True
                for c in range(n):
                    for d in range(r[c],n):
                        if not (b>=r[c] or d>=r[a]):
                            bool1 = False
                            break
                if bool1:
                    admissible.append((a,b))
    else:
        for a in range(n):
            for b in range(a,r[a]):
                bool1 = True
                for c in range(n):
                    for d in range(r[c],n):
                        if not (b>=r[c] or d>=r[a]):
                            bool1 = False
                            break
                if bool1:
                    admissible.append((a+1,b+1))
    return admissible
def partition(d,vec):
    """
    d is a Dyck path and vec an admissible vector. Return the partition associated to it. 
    vec = (a,b)
    to construct it we look at the path p(1,n) 1->n and we split it as
    p(1,n)=u = p(1,a)p(a,b)p(b,n) = v
    M+ is a partition of 1,a-1
    M- is a partition of b+1,n
    M_0 = [a,b] the interval a,b.
    to construct M- we write p(b,n) = v_1...v_t where v_i are not relation in our algebra and v_ialpha is a relation for any non trivial path. 
    Then M-_1 = [b+1,t(v_1)], [t(v_1)+1,t(v_2)] etc
    
    to construct M+, we write p(1,n) = u_s...u_1 where u_i are not relation and alpha u_i is a relation. 
    Then M_+ = [source(u_i),source(u_i+1)-1] 
    
    to access relations we use the Kupish series i+c[i] is the minimal relation starting at i. Convetion, it is a relation if i+c[i] is a vertex of our quiver. 
    """
    c = dyck_to_kupish(d)
    n = len(c)
    Q0 = list(range(1,n+1))
    r = [i+c[i-1] for i in range(1,n+1)]
    rel_min = [(i,i+c[i-1]) for i in range(1,n+1) if i+c[i-1]<=n]
    rel_alg = []
    for i in range(1,n+1):
        for j in range(i+1,n+1):
            if j>=r[i-1]:
                rel_alg.append((i,j))
    (a,b)=vec
    u = (1,a)
    v = (b,n)
    Sminus = [b]
    index = b
    while index<n:
        index = r[index-1]-1
        if index<n:
            Sminus.append(index)
    Sminus.append(n)
    Splus = [a]
    index = a
    while index > 0:
        candidates = [i for i in range(1,index+1) if r[i-1]  <= index]
        if not candidates:
            break
        index = candidates[-1]+1
        Splus.append(index)
    if 1 not in Splus:
        Splus.append(1)
    Splus.reverse()
    nminus= len(Sminus)
    nplus = len(Splus)
    d0 = {0 : list(range(a,b+1))}
    dm = {i : list(range(Sminus[-i-1]+1,Sminus[-i]+1)) for i in range(-nminus+1,0)}
    dp = {nplus-i :  list(range(Splus[i-1],Splus[i])) for i in range(1,nplus)}
    d = dm | d0
    d = d | dp
    #print(d)
    inverse = {x: k for k, L in d.items() for x in L}
    # a relation is small if it is between two successive blocs
    small_rel = [ x for x in rel_alg if inverse[x[0]]==inverse[x[1]]+1]
    #print(inverse)
    #print(small_rel)
    # relations for the poset.
    # Type 1 and 5 are easy: each bloc (non zero) is a total order from 1...n
    rel_pos = []
    for i in range(-nminus+1,nplus):
        if i != 0:
            bloc = d[i]
            rel_pos += [tuple([bloc[j],bloc[j+1]]) for j in range(len(bloc)-1)]
    bloc = d[0]
    rel_pos += [tuple([bloc[j],bloc[j+1]]) for j in range(len(bloc)-1) if not (bloc[j],bloc[j+1]) in rel_alg]
    # type 2
    rel_pos += [(Sminus[i+1],Sminus[i]) for i in range(len(Sminus)-1)]
    rel_pos += [(Splus[i+1],Splus[i]) for i in range(len(Splus)-1)]
    # type 3 are relatioins induced by small relatioins
    #print(rel_pos)
    for s in small_rel:
        c = s[0]
        l = inverse[c]
        if l<0:
            rel_pos += [(s[0],x) for x in range(s[1],n+1)]
        if l==0:
            if c != b:
                rel_pos += [(s[0],x) for x in range(s[1],n+1)]
    for s in small_rel:
        c = s[1]
        l = inverse[c]
        if l>0:
            rel_pos += [(x,s[1]) for x in range(1,s[0]+1)]
        if l==0:
            if c!=a:
                rel_pos += [(x,s[1]) for x in range(1,s[0]+1)]
    # mixte relations between positive and negative part
    # First type are related to small relations involving a and b.
    if (a,r[a-1]) in small_rel:
        #print(a)
        d = r[a-1]
        for srel in small_rel:
            if srel[1]==b:
                c = srel[0]
                for e in range(1,c+1):
                    for f in range(d,n+1):
                        rel_pos.append((e,f))
    if a==b:
        for e in range(1,a):
                for f in range(a+1,n+1):
                    rel_pos.append((f,e))
    #print(rel_pos)
    return Poset((range(1,n+1),rel_pos))
def all_posets(d):
    """
    return all thje posets derived equivalent to d
    """
    ad = admissible_vertices(d)
    res = []
    for v in ad:
        P = partition(d,v)
        res.append([P,v])
    return res
def random_test(n):
    """
    test la fonction d'avant 
    avec un chemin de dyck de taille n
    """
    D = DyckWords(n)
    d = D.random_element()
    g = dyck_to_coxeter(d)
    ad = admissible_vertices(d)
    for v in ad:
        P = partition(d,v)
        if not g== P.coxeter_polynomial():
            return v
    return True
def random_self_dual(n):
    """
    test la fonction d'avant 
    avec un chemin de dyck de taille n
    """
    D = DyckWords(n)
    d = D.random_element()
    g = dyck_to_coxeter(d)
    ad = admissible_vertices(d)
    res = []
    res2 = []
    for v in ad:
        P = partition(d,v)
        print(P.is_self_dual())
        res.append(P)
    return res


