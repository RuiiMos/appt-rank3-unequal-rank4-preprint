"""Rational replay: dominance cone beta<=11/20. No sampled operator premise."""
from fractions import Fraction as F
from math import isqrt
import json
import sympy as sp

B=F(11,20)
SQ2=F(14143,10000)
assert SQ2**2>=2
assert 2*(1-F(5,6))==F(1,3) and 1-B**2>F(5,6)**2
assert B+B/6+F(1,3)<1
assert (1+B**2/4)**2<F(5,4) and B**2<F(1,3)
N=10**12

def bot(r):
    assert r>=0
    return F(isqrt(r.numerator*N*N//r.denominator),N)

def top(r):
    return bot(r)+F(1,N)

def small():
    u=F(1,16);x=1-u
    # delta<=4u^2<=u/4. chi<=C*u. q<=u+(x+gamma)*chi/(1+sqrt(1-chi)).
    assert x**3>u
    C=2*F(1,4)**2/(x*(x-F(1,4))**2)
    assert C*u<1
    Q=1+F(5,4)*C/(1+bot(1-C*u))
    assert Q<F(6,5)
    assert x-Q*u-top(Q*u)>F(33,100)
    assert (SQ2+F(3,4))*Q*top(u)<bot(x)
    assert 1-2*Q**2*u/x>F(2,5)
    return {'u_le':'1/16','delta_over_u_le':'1/4','chi_over_u_le':str(C),'q_over_u_lt':'6/5'}

def cell(lo,hi,cap=B):
    # closed [lo,hi]. x=x_low throughout. v<=X; A<=alpha^2 denotes the lower bound here.
    x=1-hi
    v=bot(x*lo)
    if 4*lo>=cap**2*(1-lo):
        v=max(v,(lo+cap**2*(1-lo)/4)/cap)
    A=x*x+v*v
    if A>1: return 'mass'
    if A<F(4,5):return 'refine'
    w=x*v
    if w*w>A*(1-A):return 'wedge'
    # t=delta; w<=t+sqrt(A(1-A-t)). If t>=w then t<=1-A, but w>=1-A in surviving cells.
    if w<=1-A:return 'refine'
    D=A*A/4-A*(w+A-1)
    assert D>=0
    de=w-A/2+top(D)
    assert de>0 and v>0
    ga=top(1-A)
    if ga>=x:return 'refine'
    chi=2*de*de/(v*v*(x-ga)**2)
    if chi>=1:return 'refine'
    q=hi+(1-lo+ga)*chi/(1+bot(1-chi))
    if q>=F(1,2):return 'refine'
    M=q+top(q*(1-q))
    if hi>F(151,1000) or de>=F(8,25)*lo or q>=F(34,25)*lo:return 'refine'
    if x-M<=F(33,100) or 1-2*q*q/(x*lo)<=F(2,5) or v<=(SQ2+F(3,4))*q:return 'refine'
    return 'survive'

def exact_cover():
    stats={k:0 for k in ['mass','wedge','survive']}
    stack=[(F(1,16),F(1,2),0)];width=F(0);mx=0
    while stack:
        lo,hi,i=stack.pop();key=cell(lo,hi)
        if key=='refine':
            assert i<23,(lo,hi,i)
            mi=(lo+hi)/2
            stack.extend([(lo,mi,i+1),(mi,hi,i+1)])
        else:
            stats[key]+=1;width+=hi-lo;mx=max(mx,i)
    assert width==F(7,16)
    return dict(stats=stats,max_depth=mx,total_width=str(width))

def symbols():
    x,u,v,d,g,b,c,p,q,alpha,P,S,Z,H,T,K,a,r,t,k,y,z=sp.symbols('x u v d g b c p q alpha P S Z H T K a r t k y z',real=True)
    def zero(f):assert sp.simplify(f)==0,f
    zero((u+g*x)**2-4*g*u*x-(u-g*x)**2)
    zero((x*v-d)**2-a*(1-a-d)-((d-x*v+a/2)**2-(a*a/4-a*(x*v+a-1))))
    zero(((x**3*u-d*2*x*v+d*d)-x*(1-x-d) - (d*x*(1-2*v)+d*d-x*(1+x)*u**2)).subs(x,1-u))
    zero(u+b*b*x/4-sp.sqrt(2)*b*q-(u-2*q*q/x)-x/4*(b-2*sp.sqrt(2)*q/x)**2)
    zero((b*b-c*(1-c))-(b*b+c*c-c))
    zero(2*(1-r)*(1-c) - (1-r*r-c*c) - (c-(1-r))**2)
    zero(p*b+q*c-p*p-q*q-(p*(b-p)+q*(c-q)))
    zero((T+K)**2-(T-K)**2-4*T*K)
    zero(g*p+P**2*d/(4*g)-P*y-((2*g*p-P*y)**2+P**2*(p*d-y**2))/(4*g*p))
    zero(4*g*alpha+d*H/(4*g)-2*z - ((4*g*alpha-z)**2+alpha*d*H-z**2)/(4*g*alpha))
    zero((S+alpha**2/(8*S))**2-S**2-alpha**2/4-alpha**4/(64*S**2))
    assert F(8,25) < 4*F(2,5)*F(33,100)
    assert max(B**2/4,F(1,12))==F(1,12)
    # Exact crossing B=A on normalized APPT rays: b²=c(1-c), g=c/4.
    zero(((1-c/4)+c*(1-c)/(4*(1-c)))-1)
    endpoint=4*k**2/(1+4*k**2)
    zero((2*k*(1-endpoint))**2+endpoint**2-endpoint)
    zero((1-k*k*(1-c)) + (2*k*(1-c))*k + c*k*k - (1+k*k))
    assert F(1,3)**2*2<B**2 and F(2,5)**2+F(1,5)**2<B**2
    assert 4*F(8,25)**2/(1+4*F(8,25)**2)<B**2<(2*F(8,25)*(1-F(1,20)))**2
    return True


def matrix_checks():
    # Exact normalized complex vector, nonproduct, not in Schmidt bases.
    I=sp.I
    psi=sp.Matrix([1,I,0,1-I,1+I,1,-1,0,2*I]); psi=psi/sp.sqrt((psi.H*psi)[0])
    rho=psi*psi.H
    A=sp.Matrix(3,3,lambda i,j:sum(rho[3*i+b,3*j+b] for b in range(3)))
    D=sp.Matrix(3,3,lambda i,j:sum(rho[3*a+i,3*a+j] for a in range(3)))
    kr=sp.kronecker_product
    T=(kr(psi,sp.eye(9))-kr(sp.eye(9),psi))/sp.sqrt(2)
    R=sp.zeros(81)
    for i in range(9):
        for j in range(9):R[9*i+j,9*(3*(j//3)+i%3)+3*(i//3)+j%3]=1
    def ze(M):assert all(sp.expand(t)==0 for t in M)
    ze(T.H*T-sp.eye(9)+rho)
    ze(T.H*R*T-kr(A,sp.eye(3))+kr(sp.eye(3),D))
    # General PSD rank-two test matrix partition A,B,D; no diagonal Gram assumption for A,B.
    X=sp.Matrix([[1,I],[2+I,1],[I,1-I],[1,2],[3*I,1],[1+I,2-I]])
    Y=X*X.H; GA=X[:2,:].H*X[:2,:]; GB=X[2:4,:].H*X[2:4,:]
    assert sp.expand(sp.trace((GA+GB)**2)-sp.trace((GA-GB)**2)-4*sp.trace(Y[:2,2:4]*Y[2:4,:2]))==0
    assert sp.expand(sp.trace(Y[:4,4:]*Y[4:,:4])-sp.trace((X.H*X)*(GA+GB))+sp.trace((GA+GB)**2))==0
    # Exact star, transition and A-dominant saturation witnesses.
    def ray(b,c,mode):
        g=max(b*b/(4*(1-c)),(b*b+c*c)/4);a=1-g
        assert a>=b>=c>0 and b*b+c*c<=B**2
        if mode=='A':
            assert g==b*b/(4*(1-c)); r=[F(1),b/(2*(1-c)),F(0)]
        else:
            assert g==(b*b+c*c)/4; r=[F(1),b/2,c/2]
        den=sum(w*w for w in r)
        spec=sorted([w*w/den for w in r]+[sign*r[i]*r[j]/den for i in range(3) for j in range(i+1,3) for sign in (1,-1)],reverse=True)
        assert a*spec[0]+b*spec[1]+c*spec[2]==1 and sum(spec)==sum(t*t for t in spec)==1
        return [str(a),str(b),str(c),mode,*map(str,spec[:3])]
    return [ray(F(1,3),F(1,3),'B'),ray(F(2,5),F(1,5),'A'),ray(F(2,5),F(1,5),'B'),ray(F(1,2),F(1,20),'A')]
if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(small=small(),cover=exact_cover(),symbolic=symbols(),matrix=matrix_checks()),separators=(',',':')))
