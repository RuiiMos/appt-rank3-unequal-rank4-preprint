"""Independent exact red-team of W4 S2 edges, including the W4 S1 edge patch.
python -B w4_chief_redteam_s2_edges.py; no writes.  Use --independent for just the new checks.
"""
from fractions import Fraction as F
from math import isqrt,lcm
from pathlib import Path
from collections import Counter
from itertools import combinations
import hashlib,sys,json,subprocess
if not __debug__: raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent

def replay(name,report):
    ref=json.loads((root/report).read_text()); path=root/name
    sha=hashlib.sha256(path.read_bytes()).hexdigest(); assert sha==ref['script_sha256']
    ans=json.loads(subprocess.check_output([sys.executable,'-B',str(path)]));assert ans==ref['checks']
    return {'sha256':sha,'equal_all_fields':True,'results':ans}

def identities():
    import sympy as s
    x,y,z,m,t,k,u,j,q=s.symbols('x y z m t k u j q');r=s.sqrt(2)-1
    D=1-x*x-y*y-z*z-m*m-t*t;Q=x+z-1;J=y-m;L=Q+J
    def zero(e): assert s.cancel(e)==0,e
    zero(2*(x*z-y*m)-D-2*Q-Q**2-J**2-t*t)
    zero(2*(x*y+x*z+y*z-m*(x+y+z))-D-2*L-L**2-t*t)
    zero((k-r)*(k+1+s.sqrt(2))-k*(2+k-1/k))
    zero(2*(x+y)/(2+k)+(1-1/(k*k+2*k))*z-1-(2*(x+y+z-1)-k*(1-z)-z/k)/(2+k))
    zero((1+2*k-k*k)*x+2*k*(y+z)-(1+2*k)-k*(2*(x+y+z-1)-k*x-(1-x)/k))
    for sign in [-1,1]:
        h=x if sign>0 else z
        sub={y:u-sign*q,m:u-sign*q-j,(z if sign>0 else x):1-h+sign*q}
        zero(D.subs(sub)-2*(h*(1-h)-u**2)-2*sign*(h+2*u-1)*q-2*u*j+2*q*q+(sign*q+j)**2+t*t)
    # Analytic corner, directed rational checks including signs of both absorbed terms.
    lo,hi=F('.94'),F('1.06');z0=F('.14644660')
    assert (2-4*z0)**2>2 and (1+F('.4142'))**2<2<F('1.414214')**2
    assert z0>F('.121')*F('1.208') and z0*(1-z0)>F('.35355')**2
    assert 2*(1-z0-2*F('.35355'))<F('.3') and 2*(1-z0)<F('1.708')
    assert F('.16')*F('.84')<F('.367')**2 and F('.68')>F('1.8')*F('.367')
    assert 0<5*F('.35355')-F('1.5')<5*F('.367')-F('1.5')<F('.34')
    assert F('9.5')*lo>F('1.42')*hi**2 and F('4.5')*lo**2-F('1.708')*hi**3-hi**2/2>1
    assert F('1.66')**2>1700*F('.001')*F('.34') and 340*F('.001')**2*(hi-lo)<F('.24')
    spec=[16000,4001,4001,999,999,0,0,-4000,-4000];p=sorted(a*b for a,b in combinations(spec,2));delta=18000**2-sum(a*a for a in spec)
    rat=F(sum((a+b)**2 for a,b in zip(p,p[::-1])),delta**2)
    assert sum(spec)==18000 and delta>0 and 7*spec[0]+4*sum(spec[1:3])>8*18000 and rat<1
    return {'identities':'PASS','corner':'PASS','pseudo_ratio':str(rat)}

# Linear combinations of products of linear forms, integer congruence tests via Bareiss.
def pd(terms,n=7):
    d=lcm(*(c.denominator for c,_,_ in terms)); M=[[2*d*int(i==j) for j in range(n)] for i in range(n)]
    for c,l,r in terms:
        t=int(c*d)
        for i in l:
            for j in r:M[i][j]+=t;M[j][i]+=t
    # Bareiss pivots are the leading principal determinants; no floating point.
    prior=1
    for i in range(n):
        b=M[i][i]
        if b<=0:return False
        for j in range(i+1,n):
            for k in range(i+1,n):
                val=b*M[j][k]-M[j][i]*M[i][k];assert val%prior==0
                M[j][k]=val//prior
        prior=b
    return True

def pd_covers():
    x,y,z,m,n,r,T=([i] for i in range(7))
    def normalize(vec,s=10**4):
        D=isqrt(s*s*sum(i*i for i in vec)-1)+1
        v=[F(i*s,D) for i in vec];assert sum(i*i for i in v)<=1;return v
    candidates=[(99,0,14),(98,20,0),(98,17,9),(98,2,20),(93,20,30),(91,41,0),(91,37,20),(86,32,39),(82,54,0),(83,49,27),(70,48,52),(66,66,35),(65,66,50),(65,70,28),(71,71,0),(70,70,16),(66,65,38),(70,70,9)]
    def base(edge,l,h,cut=False):
        w=[2/(2+l)]*2+[1-1/(h*h+2*h)] if edge==1 else [1-l*l/(1+2*l)]+[2*h/(1+2*h)]*2
        a=[(-w[i]*w[j],[i],[j]) for i in range(3) for j in range(3)]
        if cut:a+=[(F('.4'),x,x)]+[(-F('.4')*F('.835')*v,x,[i]) for i,v in enumerate(w)]
        return a
    def first(A,B,C,mode=0):
        neg=[[(x,m),(y,m),(x,n)],[(x,m),(x,n),(y,m)],[(x,m),(x,n),(x,r)]][mode]
        return [(A,x,y),(B,x,z),(C,y,z)]+[(-a,b,c) for a,(b,c) in zip((A,B,C),neg)]
    def cover(l,h,test,depth=0):
        if test(l,h):return 1
        assert depth<20
        mid=(l+h)/2
        return cover(l,mid,test,depth+1)+cover(mid,h,test,depth+1)
    stats=Counter()
    def large(l,h):
        a=base(edge,l,h)
        for p in range(3):
            for v in candidates:
                if pd(a+first(*normalize(v),p)):
                    stats[str(v)]+=1;break
            else:return False
        return True
    counts=[]
    for edge,start in [(1,'.47'),(2,'.605')]:counts.append(cover(F(start),F(1),large))
    assert sum(stats.values())==133
    def tip(l,h):
        a=base(1,l,h);D=a+[(1,x,y),(-1,x,m)]
        def pen(t):return [(t*F('.121'),x+y,x+y),(-t,x+y,z)]
        if not pd(D+pen(F('.17'))+[(F('.3'),y,m),(-F('.3'),x,n)]):return False
        if not pd(D+pen(F('.8'))+[(F('.8'),x,z),(-F('.8'),m,n)]):return False
        return any(pd(a+first(*normalize(v))) for v in [(93,-35,12),(94,-33,13),(95,-30,14),(96,-22,16),(97,-14,18)])
    c1=cover(F('.4142'),F('.47'),tip);assert c1==16
    def tip2(l,h):
        a=base(2,l,h,cut)
        if mode<0:return pd(a+first(*normalize((63,76,18),10**5)))
        i,j,k=[(64,68,25),(63,71,23),(66,70,19),(72,61,25),(71,64,22),(72,64,19)][mode]
        A,B,C,_=normalize((i,j,k,k),10**5)
        a+=[(A,x,y),(-A,x,m),(B,x,z),(-B,x,n),(C,z,n),((C,y,n) if mode<3 else (C,z,m))]
        return pd(a+[[(-C,x+y,T)],[(-C,x+m,T)],[(-C*F('1.414214'),x,T)]][mode%3])
    c2=[]
    for cut in [False,True]:
        leaves=[]
        for mode in range(0 if cut else -1,6):
            leaves.append(cover(F('.5') if cut or mode<0 else F('.57'),F('.57') if cut else F('.605'),tip2))
        c2.append(leaves)
    assert c2==[[9,3,3,5,3,4,6],[28,11,16,20,11,16]]
    return {'large_leaves':counts,'pd_checks':sum(stats.values()),'complete_large_tests':3*sum(counts),'e1':c1,'e2':c2}

# Independent common adaptive cover for both signs, scale 10^12, stronger positive Q deficit.
N=10**12
def up(x,y):return -(-x//y)
def ceilrt(x):return isqrt(x-1)+1 if x else 0

def one(sign):
    stats=Counter(); mx=0; leak=F(0)
    def visit(b,depth):
        nonlocal mx,leak
        mx=max(mx,depth); (l,h),(v,V),(d,D)=b
        if sign==1:
            x,X=l,h;z=N-h+d*v//N;a=isqrt(h*(N-h));A=ceilrt(l*(N-l));M=2*(h-N+2*A)
        else:
            z=l;x=max(N//2,N-h-up(D*V,N));X=N-l-d*v//N;a=isqrt(l*(N-l));A=ceilrt(h*(N-h));M=2*(N-l-2*a)
        if X<x:return 'x'
        y=a-up(D*V,N) if sign>0 else a+d*v//N
        if sign<0: assert (y-d*v//N)**2<=l*(N-l) and N*(y-a)<=d*v
        if y>X:return 'y'
        C=x*x+z*z; R=N*N-max(M*v,M*V);B=2*A
        w=0;W=ceilrt(up(N**4,C));f=0
        for _ in range(8):
            H=2*v*v+((v+w) if sign>0 else max(0,w-V,v-W))**2
            w=max(w,(R*N+d*H)//(N*B)); S=(B*W-R)*N-d*H
            if w>=W or S<=0:return 'hs'
            f1=N//2+(v if sign>0 else -V)+d*(v*v+w*w)//(2*N*N)
            f2=N//2+(V if sign>0 else -v)+up(D*(V*V+W*W)+S,2*N*N)
            f=max(f,f1,-f2)
            if f>=N:return 'd2'
            W=min(W,ceilrt(up((N*N-f*f)*N*N,C)))
            if w>=W:return 'w'
        L=N**4-C*w*w-N*N*f*f
        if L<=0:return 'L'
        T=ceilrt(up(D*S,N*N));m=y-up(D*W,N) if sign>0 else a+min((v-W)*d,(v-W)*D)//N
        g=z*y-X*T;h0=z*m-X*T;P=g*h0
        if min(z,m)>T and min(g,h0)>0:
            if sign<0 and h<=16*N//100 and D<=N//1000 and min(v,w)>=94*N//100 and max(V,W)<=106*N//100 and 1000*P>=N**4:return 'corner'
            loss=X*(min(X,N//2+(0 if sign>0 else up(D*V,N)))+T)
            # Z >= [2(w+signed_v)*N^2 P - loss*D*L]/(N^3 P)
            E=D*D*L;den=N*N*P;Z=2*(w+(v if sign>0 else -V))*den-loss*D*L
            if 25*E<6*den and Z>0 and Z*Z>5*E*den*N*N:
                if E*leak.denominator>den*leak.numerator:leak=F(E,den)
                return 'monge'
        assert depth<65,(sign,b,w,W)
        i=max(range(3),key=lambda j:(b[j][1]-b[j][0])*[6,1,3][j]);lo,hi=b[i];mid=(lo+hi)//2
        assert lo<mid<hi
        for part in [(lo,mid),(mid,hi)]:
            t=visit(b[:i]+[part]+b[i+1:],depth+1)
            if t:stats[t]+=1
    visit([(N//2,N) if sign>0 else (14644660*N//10**8,N//2),(0,N//2 if sign>0 else 3*N),(0,N//2)],0)
    assert stats['monge']>0
    return {'depth':mx,'leaves':dict(stats),'ell_upper_noncorners':str(leak)}

def small_anchor():
    # Edge E only. X >= sqrt(2)*(u+x/8) even near u=0. No small-u limiting argument.
    def down(a):return F(isqrt(a.numerator*N*N//a.denominator),N)
    def rt(a):return down(a)+F(1,N)
    def cover(test,box):
        q=[(box,0)];c=Counter();mx=0
        while q:
            b,d=q.pop();mx=max(mx,d);r=test(*b)
            if r:c[r]+=1;continue
            assert d<45,b
            i=max(range(len(b)),key=lambda j:b[j][1]-b[j][0]);lo,hi=b[i];mid=(lo+hi)/2
            for p in [(lo,mid),(mid,hi)]:q.append((b[:i]+[p]+b[i+1:],d+1))
        return dict(counts=dict(c),depth=mx)
    def match(ub,gb):
        u,U=ub;g,G=gb;x=1-U;X=1-u;Y=down(F(2))*(u+X/8);D=1-x*x-Y*Y-g*g
        if D<0:return 'mass'
        if x*Y>D+X*G:return 'reverse'
        h=min(x*x/2,(x-G)**2/(1+2*G*G/(x*x)));chi=D*D/(h*Y*Y)
        if chi>=1 or D>min(F('.45')*u,F('.1')):return
        Q=U+(X+G)*chi/(1+down(1-chi))
        if Q<=F('.26') and Y>=Q+F('.22')*rt(Q):return 'product'
    def anchor(qb,ab,fb=None):
        q,Q=qb;a,A=ab;p=1-Q;d=Q*(1-a);al=Q*A;t=rt((1-q)*d)
        rem=F('.225')-a*(p-t-al/4)
        if rem<0:return 'alpha'
        gap=p-t-3*al/2
        if gap<=0 or A==1:return
        den=p-d-al*d/gap
        if den<=0:return
        z=rem/F('1.26')
        if fb is None:
            if q*(1-z*z/den)>=F('.165'):return 'eta'
            return
        f,H=fb;k=F('.875')/den;B=F('.533');R=down(1-H*H);U=down(p*(1-A))
        C=(1-Q/p-k*z*z)/(rt((1-q)*(1-a))+A*rt(Q)/2)
        if C<=0:return
        e=k*z/C + A*rt(Q*k/(2*C*U))
        if e>=1:return
        V=k*al*H*H/(2*(1+R)*(1-e))**2;v=V*H*H
        if v>=F('.5'):return
        P=(F('.5')-v)/rt(1-f*f);Pmax=B/R
        if P>Pmax:return 'P'
        j=max(F(0),F('.5')-rt(B*v))**2
        if not j:return
        J=B*V*H+Pmax*max(F(0),B-f*P)
        if a*j>(1-a)*J*H:return 'J'
        h1=rt(d/p)*J/j;H0=min(h1*H,A*rt(Q)/U)
        r=1-h1-2*rt(V*H0/P)
        if r>0 and V*B<j*r*r:return 'gap'
    for t in [F('.22'),F('.63')]:assert 4*t*t*(F('.455')-t*t)>F('.225')**2
    assert F('.165')/F('.835')<F('.25') and F(57,107)<F('.533')
    return {'M':cover(match,[(F(0),F('.165')),(F(0),F('.5'))]),
            'eta':cover(anchor,[(F('.2'),F('.26')),(F(0),F(1))]),
            'weighted':cover(anchor,[(F(0),F('.2')),(F(0),F(1)),(F(0),F('.71'))])}

def complex_tests():
    # Exact Gaussian-rational unitary eigenbasis; genuine local A swap in dimension 3x3.
    import sympy as s
    pairs=list(combinations(range(9),2));n=len(pairs);R=s.zeros(n)
    for l,(i,j) in enumerate(pairs):
        a,b=3*(j//3)+i%3,3*(i//3)+j%3
        R[pairs.index(tuple(sorted((a,b)))),l]=1 if a<b else -1
    v=s.Matrix([1,s.I,1+s.I,0,1,0,0,s.I,0]);U=s.eye(9)-2*v*v.H/(v.H*v)[0]
    L=s.Matrix(n,n,lambda i,j:s.expand(U[pairs[i][0],pairs[j][0]]*U[pairs[i][1],pairs[j][1]]-U[pairs[i][0],pairs[j][1]]*U[pairs[i][1],pairs[j][0]]))
    A=(L.H*R*L).applyfunc(s.expand);B=A.multiply_elementwise(A.conjugate()).applyfunc(s.expand)
    assert A==A.H and any(e.has(s.I) for e in A) and B==B.T and B*s.ones(n,1)==s.ones(n,1)
    count=0
    for ev in [[9,4,3,1,0,0,0,-1,-4],[9,4,4,4,1,0,0,-4,-4],[9,4,4,2,0,0,0,-2,-2],[8,5,4,1,0,0,0,-1,-3]]:
        vals=[ev[i]*ev[j] for i,j in pairs];order=sorted(range(n),key=lambda i:-vals[i]);p=[vals[i] for i in order];C=B.extract(order,order)
        energy=sum(C[i,j]*(p[i]+p[j])**2 for i in range(n) for j in range(n))/2
        opt=sum((p[i]+p[-1-i])**2 for i in range(n))//2
        S=s.zeros(n+1);cost=0
        for i in range(1,n+1):
            for j in range(1,n+1):
                S[i,j]=C[i-1,j-1]+S[i-1,j]+S[i,j-1]-S[i-1,j-1]
                c=S[i,j]-max(0,i+j-n);assert c>=0
                if max(i,j)<n:cost+=c*(p[i-1]-p[i])*(p[j-1]-p[j])
        f=[0,1,2,n-3,n-2,n-1];ell=6-sum(C[i,j] for i in f for j in f)
        assert energy==opt+cost and cost>=ell*(p[2]-p[3])*(p[-4]-p[-3])
        count+=1
    return {'complex_3x3_exact_monge_cases':count,'wedge_slots':n,'tie_cases':True}

if __name__=='__main__':
    data={'identities':identities(),'pd':pd_covers(),'plus':one(1),'minus':one(-1),'M_patch':small_anchor(),'complex':complex_tests()}
    if '--independent' not in sys.argv:
        data['S2']=replay('w4_s2_edges_check.py','w4_s2_c6_audit_and_edges.json')
        data['S1']=replay('w4_s1_b_branch_check.py','w4_s1_b_branch.json')
    print(json.dumps(data,separators=(',',':')))
