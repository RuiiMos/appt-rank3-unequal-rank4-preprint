"""Outward fixed-point interval cover; no binary floating point in certificates."""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
import json
N=10**12

def lo(a,b): return N*a//b
def hi(a,b): return -(-N*a//b)
def mul(a,b): return a*b//N
def up(a,b): return -(-a*b//N)
def sq(a): return a*a//N
def sqU(a): return -(-a*a//N)
def root(a): return isqrt(max(0,a)*N)
def rtU(a): return root(a)+1

def vlow(u,U):
    # beta<=1/sqrt(2); u=1-x. u<=x/8: AMGM; otherwise decreasing in beta.
    return max(root(mul(u,N-U)),mul(root(2*N),u+(N-u)//8) if 9*u>=N else 0)

def status(u,U,x,X,D,chi):
    if D>mul(lo(45,100),u) or D>N//10 or chi>=N:return None
    Q=U+hi(up(x,chi),N+root(N-chi))
    if Q>lo(32,100) or X-Q<up(lo(22,100),rtU(Q)):return None
    return 'anchor'

def multi(u,U,g,G):
    # x*X<=delta+x*gamma if the two largest negative products use x.
    x=N-U;xx=N-u;X=vlow(u,U);D=N-sq(x)-sq(X)-sq(g)
    if D<0:return 'mass'
    if mul(x,X)>D+up(xx,G):return 'match'
    if G>=x:return None
    h=min(sq(x)//2,lo(sq(x-G),N+hi(2*sqU(G),sq(x))))
    if h<=0 or mul(h,sq(X))<=0:return None
    chi=hi(sqU(D),mul(h,sq(X)))
    return status(u,U,xx+G,X,D,chi)

def single(u,U,y,Y,m,M):
    # mu=m..M, y=w2, z=max(w3,0). Other negative products <= y*mu.
    x=N-U;xx=N-u; X=vlow(u,U)
    if Y<0 or y>xx or y>N//2+U or 2*sqU(Y)<sq(X):return 'order'
    # min valid on BOTH sides of 9u=1: split at 1/c=x/(4u), see report.
    z=max(0,root(sq(X)-sqU(Y)),min(2*u,u+(N-u)//4-hi(sqU(Y),4*u)))
    Z=min(Y,N//2+U-y)
    if z>Z:return 'order'
    X=max(X,root(sq(y)+sq(z)))
    D=N-sq(x)-sq(X)-sq(m)
    if D<0:return 'mass'
    a=mul(x,max(0,y-M));b=max(0,mul(x,z)-up(Y,M));e=mul(y,max(0,x-M))
    cost=sq(a)+sq(b)
    if cost>sqU(D):return 'match'
    if e<=0:return None
    chi=hi(sqU(D),sq(e)+sq(b))
    # When row 12 misses star, its cost alone is >=e^2; otherwise >=a^2+b^2 jointly.
    den=sq(e)-sqU(up(xx,max(0,Y-m)))-sqU(max(0,up(xx,Z)-mul(y,m)))
    if den>0:chi=min(chi,hi(sqU(D)-cost,den))
    return status(u,U,xx+M,X,D,chi)

def cover(fun,ivals,depth=69):
    stack=[(ivals,0)];stats=Counter();mx=0
    while stack:
        intervals,n=stack.pop(); key=fun(*intervals)
        if key:
            stats[key]+=1;mx=max(mx,n);continue
        assert n<depth,(fun.__name__,intervals,n,stats)
        k=max(range(0,len(intervals),2),key=lambda i:intervals[i+1]-intervals[i]);l=intervals[k];r=intervals[k+1];mid=(l+r)//2
        assert l<mid<r
        stack.append((intervals[:k]+(l,mid)+intervals[k+2:],n+1))
        stack.append((intervals[:k]+(mid,r)+intervals[k+2:],n+1))
    return dict(counts=dict(stats),depth=mx)


def anchor(q,Q,a,A,f,Fh,edge=False):
    # q=1-p; a=alpha/q; f=s/P (all interval lower,upper).
    p=N-Q;pp=N-q;D=N-A;DD=N-a;al=up(A,Q);d=up(DD,Q); t=rtU(up(pp,d));U=root(mul(p,D))
    rootQ=rtU(Q);Ut=rtU(up(pp,DD))+up(rootQ,A)//2+1
    L=min(lo(225,1000),hi(N//20,q)) if q>0 else lo(225,1000)
    surplus=L-mul(a,max(0,p-t-(al+3)//4))
    if surplus<0:return 'alpha'
    if U<=0:return None
    # delta/(2q)>=a*(p-t-alpha/4)+1.26*Z/sqrt(q)
    z=hi(surplus,lo(126,100))  # Z/sqrt(q)
    gap=p-t-(3*al+1)//2
    if gap<=0:return None
    den=p-d-hi(up(al,d),gap)
    if den<=0:return None
    if edge and q>=N//5 and mul(q,N-hi(sqU(z),den))>=lo(165,1000):return 'eta'
    if edge and Q>N//5:return None
    B=lo(533,1000) if edge else N//2
    k=hi(lo(925,1000),den)
    C=lo(N-hi(Q,p)-up(k,sqU(z)),Ut) # lower P/sqrt(q)
    if C<=0:return None
    H=hi(up(A,rootQ),U)
    # Z < alpha*c*f^2; v=k*Z^2/alpha < V*f^2.
    e1=hi(up(k,z),C)
    e2=up(up(A,rootQ),rtU(hi(k,2*mul(U,C))))
    R=root(N-sqU(Fh));RR=rtU(N-sq(f)) # r/P
    if R<=0 or e1+e2>=N:return None
    c=hi(N,2*mul(N+R,N-e1-e2))
    V=up(up(k,al),up(sqU(c),sqU(Fh))) # v/f^2
    v=up(V,sqU(Fh))
    if v>=N//2:return None
    P=lo(N//2-v,RR);Pmax=min(hi(B,R),up(B,rtU(2*N)))
    if Pmax<P:return 'P'
    j0=sq(max(0,N//2-(0 if edge else v)-rtU(up(v,B))))
    if not j0:return None
    if q>0:
        P1=(up(B,rtU(hi(pp,mul(q,D))))+1)//2 + rtU(hi(up(up(v,A),B),D))
        if P>P1:return 'g1'
    Jf=up(B,up(V,Fh))+up(Pmax,max(0,B-mul(f,P)))
    if mul(a,j0)>up(DD,up(Jf,Fh)):return 'j'
    h1=up(rtU(hi(d,p)),hi(Jf,j0))
    if f>0:h1=min(h1,hi(H,f))
    H=min(H,up(h1,Fh))
    # d-lambda_max(D) >= d*f^2*rem^2 when rem>0.
    rem=N-h1-2*rtU(hi(up(V,H),P))
    if rem>0 and up(V,B)<mul(j0,sq(rem)):return 'gap'
    return None

def edge(*args):return anchor(*args,edge=True)

def exact():
    import sympy as sp
    assert F(1,1)-F(11,20)**2/4 < F(925,1000)
    assert F(64,81)>F(3,4) and F(2*57,214)<F(533,1000)
    assert F(68,100)-F(1,2)-F(32,400)>0
    # Small u: delta<=4u^2, chi<=C*u; X>=sqrt(xu).
    x=F(15,16); u=1-x
    assert x**3>u and 2*(1-2*F(1,4))==1
    C=2*F(1,4)**2/(x*(x-F(1,4))**2)
    assert C==F(512,1815) and C*u<1-F(9,10)**2
    assert 1+F(5,4)*C/(1+F(9,10))<F(6,5)
    assert x>F(9,10)**2 and F(6,5)<F(11,10)**2
    assert F(9,10)-F(6,5)/4 > F(22,100)*F(11,10)
    # The squared concave constraint excludes the full [0.22,0.63].
    for w in (F(22,100),F(63,100)):
        assert 4*w*w*(F(455,1000)-w*w)>F(225,1000)**2
    x,u,r,y,l,g,v,j,b,c,p,q,d,a,P,T,f,R,k,h,w=sp.symbols('x u r y l g v j b c p q d a P T f R k h w',positive=True)
    def zero(t):assert sp.simplify(t)==0,t
    zero((u*l+x*(1+r*r)/(4*l)-r*y)-(u+x/4-y*y/(4*u))-(u*r-y/2)**2/u-(l-1-r*r)*(u-x/(4*l)))
    zero((x**3*u-2*x*w*v+v*v-x*(1-x-v)-v*x*(1-2*w)-v*v+x*(1+x)*u*u).subs(u,1-x))
    zero((p*(a+d)-(T+a/2)**2)-(a*(p-T-a/4)+p*d-T*T))
    zero(p*b*b/4-b*q+q*q/p-p*(b-2*q/p)**2/4)
    zero((g*p/4+P*P*d/g-P*T)-(g*sp.sqrt(p)/2-P*sp.sqrt(d))**2/g-P*(sp.sqrt(p*d)-T))
    zero(g*a+d*j/g-2*sp.sqrt(a*d*j)-(sp.sqrt(g*a)-sp.sqrt(d*j/g))**2)
    zero(b+c-r-y+(b*r+c*y)/g-((b*b+c*c)/g-(b/g-1)*(b-r)-(c/g-1)*(c-y)))
    zero((b*b/(4*(1-b))-b/4)*p+(1-2*b)*d+(1-r-b)*a-((2*b-1)*(b*p/(4*(1-b))-(a+d))+a*(b-r)))
    zero((u+x*k*k/(1+2*k))/(2*sp.sqrt(2)*k/(1+2*k))-(2*u+u/k+k*x)/(2*sp.sqrt(2)))
    assert F(165,835)<F(1,4)
    # Exact phase average for a Schmidt pair; mixed slots leave diagonal residual.
    H=sp.zeros(4)
    for phase in (1,sp.I,-1,-sp.I):
        v=sp.Matrix([b, -sp.conjugate(phase)*sp.sqrt(b*c), phase*sp.sqrt(b*c), -c]);H+=v*v.H/4
    v=sp.Matrix([b,0,0,-c]); assert H==v*v.H+sp.diag(0,b*c,b*c,0)
    # Realignment identity for the product test and a complex non-product vector.
    C=sp.Matrix([[1,2+sp.I,1],[2*sp.I,3,1-sp.I]])
    i=sp.Matrix([sp.I,1]);j=sp.Matrix([2-sp.I,1,3*sp.I]);z=sp.kronecker_product(i,j)
    def pt(M):return sp.Matrix(6,6,lambda r,s:M[3*(r//3)+s%3,3*(s//3)+r%3])
    v=C.reshape(6,1);w=(i.H*C*j)[0]
    zero((z.H*pt(v*v.H)*z)[0]-w*sp.conjugate(w))
    return 'PASS'

def run():
    assert __debug__
    data={'grid':N,'algebra':exact(),
          'anchor':cover(anchor,(0,lo(32,100),0,N,0,rtU(N//2))),
          'edge_eta':cover(edge,(N//5,lo(32,100),0,N,0,0)),
          'edge_anchor':cover(edge,(0,N//5,0,N,0,rtU(N//2))),
          'multi':cover(multi,(N//16,hi(2,3),0,N//2)),
          'single':cover(single,(N//16,hi(2,3),0,N,0,N//2))}
    print(json.dumps(data,separators=(',',':')))
if __name__=='__main__':run()
