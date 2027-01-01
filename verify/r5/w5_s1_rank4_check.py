"""K4: exact path LDL, anchor determinant, stationary filter and non-BP control.
Run python -B w5_s1_rank4_check.py. No optimization package or floating-point certificate.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb,isqrt
import json
import sympy as sp
assert __debug__

def paths(n,h=()):
    if not n:
        yield h;return
    for i in range(6):
        for j in range(6):
            if (i,j) not in h and (i==0 or (i-1,j) in h) and (j==0 or (i,j-1) in h):
                yield from paths(n-1,h+((i,j),))

POS=list(combinations(range(4),2))
CASES=[(h,alt) for h in paths(6) for alt in range(2)]
def row(i,alt):return POS[5-i if alt and i in (2,3) else i]
CUT=F(724,1000);LL=F(158504,100000)
TEMPLATES=[[65772, 66875, 23290, 23290, 0, 10801, 0, 0, 13056, 0, 0, 67810, 49183], [58940, 73270, 22199, 22199, 13104, 0, 0, 0, 18092, 0, 181, 57568, 44739], [53687, 70567, 20328, 37193, 11952, 14083, 0, 0, 0, 0, 0, 38980, 45376], [59625, 52961, 53204, 15461, 19485, 13796, 0, 0, 0, 0, 0, 0, 51372], [45472, 56671, 65149, 16290, 14514, 0, 0, 0, 0, 0, 1327, 0, 46791], [35455, 63294, 62351, 25213, 9942, 10694, 0, 0, 0, 0, 0, 0, 44241], [59188, 41019, 65992, 21226, 2925, 0, 0, 0, 0, 17506, 0, 0, 47066], [49565, 55309, 64084, 18194, 6809, 0, 0, 0, 0, 0, 0, 0, 47009], [50574, 59105, 57654, 13451, 17167, 12209, 0, 0, 0, 0, 0, 0, 51093], [45804, 61020, 61020, 15081, 15081, 0, 0, 11114, 0, 0, 0, 0, 46181]]

def pd(h,alt,certificate):
    w=[F(i,100000) for i in certificate]
    assert min(w)>=0 and sum(x*x for x in w[:6])<=1 and w[-1]*LL<1
    b=[w[-1]]*4+[F(0)]*8;b[0]+=(1-LL*w[-1])/CUT
    M=[[int(i==j)-b[i]*b[j] for j in range(12)] for i in range(12)]
    def term(pair,c):
        i,j=pair;M[i][j]+=c/2;M[j][i]+=c/2
    for t,(i,j) in enumerate(h):
        term(row(t,alt),w[t]);term((i,j+6),-w[t])
        if t:
            a,b=h[t-1];term((i,j+6),w[5+t]);term((a,b+6),-w[5+t])
    term(row(3,alt),w[11]);term(row(2,alt),-w[11])
    for i in range(12):
        if M[i][i]<=0:return False
        for j in range(i+1,12):
            if M[j][i]:
                c=M[j][i]/M[i][i]
                for k in range(i+1,j+1):M[j][k]-=c*M[k][i]
    return True

def wedge():
    assert len(CASES)==152
    counts=[0]*len(TEMPLATES)
    for h,alt in CASES:
        for j,cert in enumerate(TEMPLATES):
            if pd(h,alt,cert):counts[j]+=1;break
        else:raise AssertionError((h,alt))
    return counts

def root(r):
    assert r>=0
    N=10**12
    return F(isqrt(r.numerator*N*N//r.denominator),N)
def top(r):return root(r)+F(1,10**12)

def algebra():
    X,r,z,s,t,p,d,a=sp.symbols('X r z s t p d a',positive=True)
    poly=4*X**3-8*X**2+2*X+1
    assert poly.subs(X,sp.Rational(1585043243313016,10**15))<0<poly.subs(X,sp.Rational(1585043243313017,10**15))
    assert sp.simplify(X-1-1/(4*X)-1/(4*(X-1))-poly/(4*X*(X-1)))==0
    assert F(12072,10000)**2<2 and (2*F(12072,10000)-1)**2>2>(2*F(12071,10000)-1)**2
    assert F(585,1000)**2>F(3,10) and F(1585,1000)*(F(1585,1000)-F(12072,10000))>F(1,2)
    assert F(169,100)-F(69,100)*F(153,1000)<LL
    # k=1 determinant: z>=.3, r>=0. Compactify r=x/(1-x), z=.3+.7y.
    h=sp.Rational(585,1000)
    F0=(h*r*r+sp.Rational(3778,10000)-r*(1-z)+sp.Rational(207,1000)*z*z)*(h*r*r+sp.Rational(85,1000)+z*z/2)-r*r*z*z
    x,y=sp.symbols('x y')
    R=sp.cancel((1-x)**4*F0.subs({r:x/(1-x),z:(3+7*y)/10}))
    def check(l,u,m,n,depth=0):
        P=sp.Poly(sp.expand(R.subs({x:l+(u-l)*x,y:m+(n-m)*y})),x,y)
        beta=[sum(P.nth(i,j)*comb(k,i)*comb(w,j)/(comb(4,i)*comb(4,j)) for i in range(k+1) for j in range(w+1)) for k in range(5) for w in range(5)]
        if min(beta)>0:return [min(beta)]
        assert depth<8
        if depth%2==0:return check(l,(l+u)/2,m,n,depth+1)+check((l+u)/2,u,m,n,depth+1)
        return check(l,u,m,(m+n)/2,depth+1)+check(l,u,(m+n)/2,n,depth+1)
    cert=check(sp.S(0),sp.S(1),sp.S(0),sp.S(1))
    return dict(bernstein_cells=len(cert),bernstein_min=str(min(cert)))

def stationary():
    # p>=.645. Fbig and Fsmall bound the filter objective; anchor r=Q_00 eliminated.
    l=F('1.585'); a=F('1.55'); b=F('.45'); c=F('1.45'); C=F('.645')
    # Fbig after maximizing r, linear terms condensed; monotone in p.
    const=3*b-l*b;cp=a-3*b+1/(4*b)-l*F('1.1');ca=1-3*b+c*c/(4*b)-l*F('.55')
    assert cp<0 and ca<0
    def large(u,v):
        d=1-C-u
        loss=max(0,root(C+c*c*u)-4*b*top(d))**2/(4*b)
        return const+cp*C+ca*u+v*v/(4*(a*C-b*d))-loss
    # Fsmall: bound p-variation of the sqrt argument separately; remaining terms decrease.
    assert C>F(1,2) and a*a<4
    def small(u,v):
        d=1-C-u
        # pd decreases for p>=.645 at fixed alpha.
        # bound a^2*p^2/4+p(1-p-alpha) by its value at C plus the completed-square increment
        U=a*a*C*C/4+C*d+max(F(0),1-2*(1-a*a/4)*C-u)**2/(4-a*a)+v*top(C*d)+v*v/4
        return a*C/2+top(U)+c*top(v*d)+v+b*2*d-l*(b+F('1.1')*C+F('.55')*u)
    assert a/2-l*F('1.1')<0
    def cover(f):
        stack=[(F(0),1-C,0)];mx=0;cnt=0;worst=-10
        while stack:
            u,v,i=stack.pop();val=f(u,v)
            if val<0:cnt+=1;mx=max(mx,i);worst=max(worst,val);continue
            assert i<25,(u,v,val)
            mid=(u+v)/2; stack.extend(((u,mid,i+1),(mid,v,i+1)))
        return [cnt,mx,int(-worst*10**9)]
    return dict(large=cover(large),small=cover(small))

def obstruction():
    # 0-based, basis id=3*i+j. A rational Hermitian non-BP operator.
    R=sp.Rational;a=R(1,25);e=R(63,1000);c=(1-a)/653
    s=[19,16,6];W=sp.zeros(9)
    for i in range(3):
        for j in range(3):W[3*i+j,3*j+i]=s[i]*s[j]*c
    W[2,2]=W[6,6]=a/2
    for i in [2,6]:
        for j in [5,7]: W[i,j]=W[j,i]=e/2
    p=361*c;d=292*c;C2=(304*c)**2+(114*c)**2
    assert sp.trace(W)==1 and W==W.T and C2==p*d and e*e<a*d
    assert W.extract([4,5,7,8],[4,5,7,8])==c*sp.Matrix([[256,0,0,0],[0,0,96,0],[0,96,0,0],[0,0,0,36]])
    # 02,20 / 12,21: symmetric block hybridizes with amplitude e, anti-symmetric decouples.
    h=a/2+114*c;g=96*c;disc=(h-g)**2+4*e**2
    k=sp.symbols('k');poly=W.charpoly(k).as_expr()
    eig=[p,304*c,256*c,36*c,-304*c,a/2-114*c,-96*c]
    assert sp.expand(poly-((k-h)*(k-g)-e**2)*sp.prod(k-z for z in eig))==0
    lo=(h+g+R(str(root(disc))))/2;hi=lo+R(1,2*10**12)
    ev=sorted([*eig,lo,h+g-hi]);Ev=sorted([*eig,hi,h+g-lo]);assert ev[-1]==p==Ev[-1]
    K4=sum(ev[-4:]);assert K4>R(15855,10000) and sum(Ev[-3:])<R(3,2) and sum(Ev[-2:])<R(12071,10000)
    T=W-W*W;delta=sp.trace(T)
    A=sp.Matrix(3,3,lambda i,j:sum(T[3*i+k,3*j+k] for k in range(3)))
    B=sp.Matrix(3,3,lambda i,j:sum(T[3*k+i,3*k+j] for k in range(3)))
    assert delta>0 and A==B and all(A[:i,:i].det()>0 for i in range(1,4))
    bounds=[(min(t),max(t)) for i,j in combinations(range(9),2) for t in [[x*y for x in (ev[i],Ev[i]) for y in (ev[j],Ev[j])]]]
    b=[sorted(p) for p in zip(*bounds)]
    rev=sum(max(abs(b[0][i]+b[0][-1-i]),abs(b[1][i]+b[1][-1-i]))**2 for i in range(36))/delta**2
    assert rev<R(2,3)
    def swap(i,j):return (3*(j//3)+i%3,3*(i//3)+j%3)
    def entry(i,j,k,l):return (W[i,k]*W[j,l]-W[i,l]*W[j,k])/2
    O=sum((entry(i,j,k,l)+entry(*swap(i,j),*swap(k,l)))**2 for i in range(9) for j in range(9) for k in range(9) for l in range(9))/delta**2
    assert O>R(7,2)
    # Entire one-parameter obstruction: interpolate Omega^2-2*delta^2 in E=e^2.
    # Changing sign of basis state 1 on each subsystem negates e and preserves the other terms.
    vals=[]
    for eta in (R(0),R(1),R(2)):
        for i in [2,6]:
            for j in [5,7]:W[i,j]=W[j,i]=eta/2
        Q=sum((entry(i,j,k,l)+entry(*swap(i,j),*swap(k,l)))**2 for i in range(9) for j in range(9) for k in range(9) for l in range(9))
        vals.append((eta**2,Q-2*sp.trace(W-W*W)**2))
    E=sp.symbols('E');excess=sp.interpolate(vals,E)
    assert excess.subs(E,e*e)==(O-2)*delta**2
    assert min(sp.diff(excess,E).subs(E,t) for t in (0,a*d))>4 and excess.subs(E,R(1,400))>0
    assert 921*c+h<R(1585,1000) and (R(1585,1000)-921*c-h)*(R(1585,1000)-921*c-g)>R(1,400)
    assert h+top(a*d)<256*c
    for i in [2,6]:
        for j in [5,7]:W[i,j]=W[j,i]=e/2
    u=sp.kronecker_product(sp.Matrix([1,-2,0]),sp.Matrix([0,0,1]));bad=(u.T*W*u)[0];assert bad<0
    return dict(excess=str(excess),p=str(p),K4_lower=str(K4),delta=str(delta),reverse_over_delta_sq_upper=str(rev),Omega_over_delta_sq=str(O),BP_test=str(bad),spectrum_floor_1e9=[int(sp.floor(z*10**9)) for z in ev[::-1]])

def run():
    print(json.dumps(dict(wedge=wedge(),algebra=algebra(),filter=stationary(),obstruction=obstruction()),separators=(',',':')))
if __name__=='__main__':run()
