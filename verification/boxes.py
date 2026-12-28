"""An independent integer expansion in the box basis, for the JSON export.

The two sides of a complex monomial are kept ordered. Products of a degree
outside the word basis are retained, without assigning a moment to them.
"""
from math import lcm
from collections import defaultdict
def verify(D):
    labels=D['idx']
    words=D['word']
    loc=[(s-1,i) for s,i,c in D['prefix'] if not c]
    half=[(a,i) for a,i in loc if a<5 and i in labels]
    assert len(half)==50 and len(loc)==75 and len(words)==70
    K=['Z','Zbad','Omega','Lfull','Lp','Lm','R0','R2','I0','I2']
    BASE=lcm(*(D[k]['den'] for k in K))
    def matrix(k):
        table=D[k]
        d=BASE//table['den']
        R=table['rows']
        assert all(i+len(r)==len(R) for i,r in enumerate(R))
        return [[d*R[min(i,j)][abs(i-j)] for j in range(len(R))] for i in range(len(R))]
    def expand(bad):
        # Every entry is scaled by 200 BASE, including 1/4, 1/2 and 1/100.
        total=defaultdict(int)
        def put(x,y,value):
            if value:
                m=(tuple(sorted(k for k in x if k)),tuple(sorted(k for k in y if k)))
                total[m]+=value
        for k,w in [('Zbad' if bad else 'Z',1), ('Omega',-1)]:
            U=matrix(k)
            for i,a in enumerate(words):
                for j,b in enumerate(words): put(a,b,200*w*U[i][j])
        if not bad: put((),(),-200*BASE)
        for sgn,k in [(1,'R'),(-1,'I')]:
            T=matrix(k+('2' if bad else '0'))
            rows=[(i,j) for i in labels for j in labels if i>j or i==j and sgn==1]
            assert len(T)==len(rows)
            for a,(i,j) in enumerate(rows):
                for b,(p,q) in enumerate(rows):
                    v=50*T[a][b]
                    for x,y,c in [(i,j,1),(j,i,sgn)]:
                        for z,t,d in [(p,q,1),(q,p,sgn)]: put((x,t),(y,z),c*d*v)
        if bad:
            def box(a,b,x,y,v):
                put(x,y,(10*(a==b)-3)*v)
                if a>=b: put(x+(7+a-b,),y,-100*v)
                if a<=b: put(x,y+(7+b-a,),-100*v)
            for sgn,key in [(0,'Lfull'),(1,'Lp'),(-1,'Lm')]:
                U=matrix(key)
                rows=loc if not sgn else half
                for p,(a,i) in enumerate(rows):
                    for q,(b,j) in enumerate(rows):
                        c=U[p][q]
                        if sgn==0: box(a,b,(i,),(j,),2*c)
                        else:
                            box(a,b,(i,),(j,),c)
                            box(9-a,9-b,(j,),(i,),c)
                            box(a,9-b,(i,j),(),sgn*c)
                            box(9-a,b,(),(i,j),sgn*c)
        resto={p:v for p,v in total.items() if v}
        print('bad' if bad else 'good',len(total),'ordered monomials,',len(resto),'nonzero coefficients')
        assert not resto,next(iter(resto.items()))
    expand(False)
    expand(True)
