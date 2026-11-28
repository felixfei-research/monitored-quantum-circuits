#!/usr/bin/env python3
"""Independent finite certificates for the shared decoupling proof.
No code from the submitted checks is imported.  All substantive comparisons
use integers, fractions, or symbolic identities; there is no Monte Carlo.
"""
from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product
import json, platform, time
import numpy as np
import sympy as sp


def choi_certificate(D):
    # Matrix units E_ab on C^D (output) tensor C^D (input).
    N=D*D
    pairs=[divmod(a,D) for a in range(N)]
    Pnum=np.zeros((N*N,N*N),dtype=np.int64)
    tested=0
    for a,b,c,d in product(range(N),repeat=4):
        ao,ai=pairs[a]; bo,bi=pairs[b]; co,ci=pairs[c]; do,di=pairs[d]
        # E[conj(theta(E_ab))*theta(E_cd)] from the four-entry
        # unitary Weingarten formula, before division by D^2-1.
        rows_id=(bo==ao and co==do)
        rows_swap=(bo==do and co==ao)
        cols_id=(bi==ai and ci==di)
        cols_swap=(bi==di and ci==ai)
        gram_num=D*D*(rows_id*cols_id+rows_swap*cols_swap)-D*(rows_id*cols_swap+rows_swap*cols_id)-(D*D-1)*(a==b)*(c==d)
        expected=D*D*(a==c)*(b==d)-D*((ao==bo)*(co==do)*(ai==ci)*(bi==di)+(ai==bi)*(ci==di)*(ao==co)*(bo==do))+(a==b)*(c==d)
        assert gram_num==expected,(D,a,b,c,d,gram_num,expected)
        Pnum[a*N+b,c*N+d]=expected
        tested+=1
    assert np.array_equal(Pnum,Pnum.T)
    assert np.array_equal(Pnum@Pnum,D*D*Pnum)
    rank=int(np.trace(Pnum)//(D*D))
    assert rank==(D*D-1)**2
    return {'D':D,'matrix_unit_pair_checks':tested,'projection_dimension':N*N,
            'projection_rank':rank,'squared_operator_norm':str(F(D*D,D*D-1)),
            'symmetric_scaled_projection_identity':True}


def compression_symbolic():
    a,r=sp.symbols('a r',positive=True)
    alpha,beta=sp.symbols('alpha beta')
    sol=sp.solve([alpha*a*a+beta*a-r*r,alpha*a+beta*a*a-r],(alpha,beta))
    coeff=sp.factor((a/r)**2*(sol[alpha]-sol[beta]/r))
    target=a*a*(r*r-1)/(r*r*(a*a-1))
    assert sp.simplify(coeff-target)==0
    residual=sp.factor(1-coeff)
    assert sp.simplify(residual-(a*a-r*r)/(r*r*(a*a-1)))==0
    return {'alpha':str(sp.factor(sol[alpha])),'beta':str(sp.factor(sol[beta])),
            'centered_squared_norm_coefficient':str(coeff),
            'one_minus_coefficient':str(residual),'symbolic_identity':True}


def cylinder_certificate(nx,ny,pattern):
    # Rectangular grid disk, every square triangulated independently.
    # Fix the top boundary: A = its left floor(nx/2) vertices; C = rest.
    vid=lambda x,y:y*nx+x
    triangles=[]
    for y in range(ny-1):
        for x in range(nx-1):
            a,b,c,d=vid(x,y),vid(x+1,y),vid(x+1,y+1),vid(x,y+1)
            if pattern=='forward' or (pattern=='alternating' and (x+y)%2==0):
                triangles += [(a,b,c),(a,c,d)]
            else:
                triangles += [(a,b,d),(b,c,d)]
    edges=defaultdict(list)
    for ti,tri in enumerate(triangles):
        for i in range(3): edges[tuple(sorted((tri[i],tri[(i+1)%3])))].append(ti)
    A={vid(x,ny-1) for x in range(nx//2)}
    C={vid(x,ny-1) for x in range(nx//2,nx)}
    B=sorted(set(range(nx*ny))-A-C)
    anchor=tuple(sorted((vid(nx//2-1,ny-1),vid(nx//2,ny-1))))
    assert len(edges[anchor])==1
    groups={}; max_free=0; max_walls=0
    for bits in range(1<<len(B)):
        spin={v:0 for v in A}; spin.update({v:1 for v in C})
        spin.update({v:(bits>>j)&1 for j,v in enumerate(B)})
        crossed=[anchor]; current=anchor; face=edges[anchor][0]
        seen=set()
        while True:
            assert face not in seen
            seen.add(face)
            tri=triangles[face]
            active=[tuple(sorted((tri[i],tri[(i+1)%3]))) for i in range(3)
                    if spin[tri[i]]!=spin[tri[(i+1)%3]]]
            assert len(active)==2 and current in active
            nex=active[1] if active[0]==current else active[0]
            crossed.append(nex)
            fs=edges[nex]
            if len(fs)==1: break
            assert len(fs)==2
            face=fs[1] if fs[0]==face else fs[0]
            current=nex
        assert len(set(crossed))==len(crossed)
        cut=set(crossed)
        adj=defaultdict(list)
        for e in edges:
            if e not in cut:
                u,v=e;adj[u].append(v);adj[v].append(u)
        L=set(A); queue=deque(A)
        while queue:
            u=queue.popleft()
            for v in adj[u]:
                if v not in L: L.add(v);queue.append(v)
        R=set(range(nx*ny))-L
        assert A<=L and C<=R
        # A simple crosscut meets exactly every edge connecting its sides.
        actual_cut={e for e in edges if (e[0] in L)!=(e[1] in L)}
        assert actual_cut==cut
        minus={v for e in cut for v in e if v in L and v in B}
        plus={v for e in cut for v in e if v in R and v in B}
        assert all(spin[v]==0 for v in minus)
        assert all(spin[v]==1 for v in plus)
        FL=L-A-minus; FR=R-C-plus
        assert not any((u in FL and v in R) or (v in FL and u in R) for u,v in edges)
        assert not any((u in FR and v in L) or (v in FR and u in L) for u,v in edges)
        path=tuple(crossed)
        constraints=tuple(sorted([(v,0) for v in minus]+[(v,1) for v in plus]))
        if path not in groups: groups[path]=[0,constraints]
        groups[path][0]+=1
        assert groups[path][1]==constraints
    for count,constraints in groups.values():
        free=len(B)-len(constraints)
        assert count==1<<free
        max_free=max(max_free,free)
    # Partition verified by unique traversal and exact cylinder cardinality;
    # coefficientwise, this also certifies the free-spin channel regrouping.
    return {'grid':[nx,ny],'triangulation':pattern,'free_spin_count':len(B),
            'spin_assignments':1<<len(B),'anchored_cylinders':len(groups),
            'largest_number_of_unconstrained_spins':max_free,
            'partition_and_cut_and_two_no_edge_conditions':True}


def reduced_density(state,keep):
    # Sparse real normalized or unnormalized vector on individual qubit legs.
    # Entries are rational; state maps bit tuples to rational amplitudes.
    keep=tuple(keep); traced=tuple(i for i in range(len(next(iter(state)))) if i not in keep)
    by_env=defaultdict(dict)
    for bits,amp in state.items():
        by_env[tuple(bits[i] for i in traced)][tuple(bits[i] for i in keep)]=amp
    rho=defaultdict(F)
    for block in by_env.values():
        for a,va in block.items():
            for b,vb in block.items(): rho[a,b]+=va*vb
    return dict(rho)


def conditional_purity_certificate():
    # Vertices (A,M,F; P,C,H). Crossing edges A-C and M-P.
    # F is a nontrivial free vertex on the A side; H is a free C-side vertex.
    # Four internal and two cut edge states, all Schmidt amplitudes 3/5,4/5.
    es=[('A','C'),('M','P'),('A','F'),('M','F'),('P','H'),('C','H')]
    leg_vertices=[v for edge in es for v in edge]
    global_state={}
    for edge_bits in product((0,1),repeat=len(es)):
        bits=tuple(x for b in edge_bits for x in (b,b))
        amp=F(1)
        for b in edge_bits: amp*=F(3 if b==0 else 4,5)
        global_state[bits]=amp
    Flegs=[i for i,v in enumerate(leg_vertices) if v=='F']
    rest=[i for i in range(len(leg_vertices)) if i not in Flegs]
    new_vertices=[leg_vertices[i] for i in rest]
    AB=[i for i,v in enumerate(new_vertices) if v in ('A','M')]
    R=[i for i,v in enumerate(new_vertices) if v in ('P','C','H')]
    rhoR=reduced_density(global_state,[i for i,v in enumerate(leg_vertices) if v in ('P','C','H')])
    expected_purity=F(337,625)**2
    # Each row gives an unnormalized rank-one vector.  All have squared norm 2.
    # Two real orthogonal bases: Bell, and a product Hadamard/computational basis.
    rows=[(1,0,0,1),(1,0,0,-1),(0,1,1,0),(0,1,-1,0),
          (1,0,1,0),(1,0,-1,0),(0,1,0,1),(0,1,0,-1)]
    traces=[]
    for row in rows:
        post=defaultdict(F)
        for bits,amp in global_state.items():
            k=2*bits[Flegs[0]]+bits[Flegs[1]]
            if row[k]: post[tuple(bits[i] for i in rest)]+=row[k]*amp
        post={k:v for k,v in post.items() if v}
        norm=sum(a*a for a in post.values())
        assert norm>0
        marginal=reduced_density(post,AB)
        purity=sum(v*v for v in marginal.values())/(norm*norm)
        assert purity==expected_purity
        condR=reduced_density(post,R)
        assert {k:v/norm for k,v in condR.items() if v}==rhoR
        traces.append(norm)
    # The 8 vectors normalized by sqrt(2) form a union of 2 ONBs.
    # Using measure 1/8 and effect 4|v><v| gives p_y=2*norm.
    assert sum(2*n for n in traces)/8==1
    return {'resource_edges':len(es),'nonzero_input_amplitudes':len(global_state),
            'rank_one_measurement_outcomes':len(rows),'conditional_cut_purity':str(expected_purity),
            'all_conditioned_R_marginals_equal_original':True,
            'all_conditional_purities_equal_cut_purity':True,
            'outcome_density_normalization':True}


def main():
    started=time.time()
    results={'description':__doc__.strip(),'python':platform.python_version(),
             'numpy':np.__version__,'sympy':sp.__version__,
             'choi':[choi_certificate(D) for D in [2,3,4,5]],
             'compression':compression_symbolic(),
             'cylinders':[cylinder_certificate(nx,ny,pat) for nx,ny in [(3,3),(4,4),(5,4)] for pat in ['forward','alternating']],
             'conditional_purity':conditional_purity_certificate()}
    results['elapsed_seconds']=round(time.time()-started,3)
    print(json.dumps(results,indent=2))

if __name__=='__main__': main()
