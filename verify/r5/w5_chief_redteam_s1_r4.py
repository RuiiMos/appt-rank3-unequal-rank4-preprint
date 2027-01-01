"""Exact independent audit of W5 rank-4 anchor; no file writes.
Run with python -B w5_chief_redteam_s1_r4.py from this directory.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
from math import isqrt,lcm
from collections import Counter
import ast,hashlib,json,sys,subprocess
import sympy as sp
if not __debug__:raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent
src=root/'w5_s1_rank4_check.py';ref=json.loads((root/'w5_s1_rank4_anchor.json').read_text())
def replay():
    sha=hashlib.sha256(src.read_bytes()).hexdigest();assert sha==ref['script_sha256']
    res=json.loads(subprocess.check_output([sys.executable,'-B',str(src)],cwd=root))
    assert res==ref['checks']
    return dict(sha256=sha,all_fields_equal=True,checks=res)

def shapes(n,cap=6):
    if not n:yield ();return
    for i in range(1,min(n,cap)+1):
        for rest in shapes(n-i,i):yield (i,)+rest

def tableaux(shape):
    if not shape:yield ();return
    for i,size in enumerate(shape):
        if i+1==len(shape) or shape[i+1]<size:
            smaller=tuple(q for q in shape[:i]+(size-1,)+shape[i+1:] if q)
            for prev in tableaux(smaller):yield prev+((i,size-1),)

def detcheck(M):
    # Sylvester minors with exact integer elimination, not S1 symmetric LDL.
    scale=lcm(*(z.denominator for row in M for z in row));n=len(M)
    B=[[int(z*scale) for z in row] for row in M];prior=1
    for i in range(n):
        pivot=B[i][i]
        if pivot<=0:return False
        for j in range(i+1,n):
            for k in range(i+1,n):
                t=pivot*B[j][k]-B[j][i]*B[i][k];assert t%prior==0;B[j][k]=t//prior
        prior=pivot
    return True

def certificates():
    # Read only the constant templates; assemble a 6-variable Schur matrix separately.
    arr=next(ast.literal_eval(s.value) for s in ast.parse(src.read_text()).body if isinstance(s,ast.Assign) and s.targets[0].id=='TEMPLATES')
    opts=[[F(t,100000) for t in v] for v in arr]
    assert all(len(v)==13 and min(v)>=0 and sum(x*x for x in v[:6])<=1 and v[12]*F('1.58504')<1 for v in opts)
    paths=[p for s in shapes(6) for p in tableaux(s)]
    assert len(set(paths))==len(paths)==76
    def verify(path,alt,template,cut):
        b=template[:6];c=[0]+template[6:11]+[0];e,f=template[11:]
        pos=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
        if alt:pos[2],pos[3]=pos[3],pos[2]
        # coefficient -N_i(b_i+c_i-c_{i-1}) with 1-based subscripts.
        D=[[F(0)]*6 for _ in range(6)]
        for i,(u,v) in enumerate(path):D[v][u]=b[i]+c[i+1]-c[i]
        a=[f+(1-F('1.58504')*f)/cut,f,f,f,F(0),F(0)]
        M=[[int(i==j)-a[i]*a[j]-sum(col[i]*col[j] for col in D)/4 for i in range(6)] for j in range(6)]
        b[2]-=e;b[3]+=e
        for t,(i,j) in zip(b,pos):M[i][j]+=t/2;M[j][i]+=t/2
        return detcheck(M)
    hist=Counter();cups=[]
    for h,alt in product(paths,[0,1]):
        j=next(i for i,v in enumerate(opts) if verify(h,alt,v,F('.724')));hist[j]+=1;cups.append((h,alt,j))
    bins=[hist[i] for i in range(len(opts))];assert bins==ref['checks']['wedge']
    weak=F('.724')
    for candidate in map(F,['.723999','.72399','.7239','.7238','.7237','.7236','.7235','.7234','.7233','.7232','.7231','.723']):
        if all(verify(h,a,opts[i],candidate) for h,a,i in cups):weak=candidate
        else:break
    # Independent partition proof of the 1.69 auxiliary bound.
    lam=F('2.45');assert lam*lam>=6
    for s in shapes(6):
        M=[[(F(1,2)-lam/F('1.69')**2)*int(i<4 and j<4)+(lam-F(i<4,2))*int(i==j)-sum(h>max(i,j) for h in s)/(4*lam) for i in range(6)] for j in range(6)]
        assert detcheck(M)
    return dict(shapes=len(list(shapes(6))),ordered_paths=len(paths),schur_pd=len(cups),first_pass_bins=bins,stronger_cut=str(weak),partitions_169=11)

def small_alpha():
    X,r,z,p,s,t,S,W=sp.symbols('X r z p s t S W');B=(1+sp.sqrt(2))/2
    pol=4*X**3-8*X**2+2*X+1
    def zero(v):assert sp.cancel(v)==0,v
    zero(X-1-1/(4*X)-1/(4*(X-1))-pol/(4*X*(X-1)))
    R=(X-1)*p*p-p*s+X*S**2-s*s-s*t
    # Positive squares modulo the defining cubic.
    zero(R-X*(S**2-s**2-t**2)-X*(t-s/(2*X))**2-(X-1)*(p-s/(2*(X-1)))**2-s*s*pol/(4*X*(X-1)))
    zero(B*(s*s+t*t)-s*s-s*t-B*(t-s/(2*B))**2)
    lo,hi=F('1.585043243313016'),F('1.585043243313017');L=F('1.585');b=F('1.2072')
    assert pol.subs(X,sp.Rational(lo))<0<pol.subs(X,sp.Rational(hi)) and 12*lo**2-16*lo+2>0
    assert (2*b-1)**2>2>(2*F('1.2071')-1)**2 and b*b<2
    assert L*(L-b)>F(1,2) and F('1.69')-F('.69')*F('.153')<L
    for z0 in [0,F('.3')]:assert (L-b)*(2-z0)+F('.207')*z0>hi-1
    assert (L-1)**2>F('.3')
    # Independent positivity via rational half-lines on each compact rectangle.
    x,y=sp.symbols('x y');h=sp.Rational(117,200)
    D=(h*r**2+sp.Rational(1889,5000)-r*(1-z)+sp.Rational(207,1000)*z*z)*(h*r**2+sp.Rational(17,200)+z*z/2)-r*r*z*z
    coeff=[]
    for i,j in product(range(3),range(2)):
        # r in [0,1/2], [1/2,1] or [1,infty], z in [.3,.65] or [.65,1].
        rr=(i+x/(1+x))/2 if i<2 else 1+x
        zz=sp.Rational(3,10)+sp.Rational(7,20)*(j+y/(1+y))
        Q=sp.Poly(sp.cancel(D.subs({r:rr,z:zz})*(1+y)**4*((1+x)**4 if i<2 else 1)),x,y)
        v=[Q.nth(a,b) for a,b in product(range(5),repeat=2)];assert min(v)>0;coeff+=v
    return dict(positive_coeffs=len(coeff),min_raw=str(min(coeff)),cubic_completion=True,small_z=True)

scale=10**18
def lower(r):return F(isqrt(r.numerator*scale*scale//r.denominator),scale)
def upper(r):return lower(r)+F(1,scale)
def stationary(C=F('.645'),b=F('.45'),L=F('1.585')):
    # Verify separate fixed-width intervals, no adaptive recursion or S1 functions.
    a=2-b;c=1+b;m=1-b
    assert C>F(1,2) and a*C>b*(1-C) and a/2<2*m*L and a*a<4
    cp=a-3*b+1/(4*b)-2*m*L;ca=1-3*b+c*c/(4*b)-m*L
    assert max(cp,ca)<0
    V=[];U=[];n=1024
    for i in range(n):
        u=(1-C)*i/n;v=(1-C)*(i+1)/n;d=1-C-u
        # Large, all p>=C: discard negative slopes in p and alpha only after combining linear terms.
        raw=b*(3-L)+cp*C+ca*u+v*v/(4*(a*C-b*d))
        loss=max(0,lower(C+c*c*u)-4*b*upper(d))**2/(4*b)
        V.append(raw-loss)
        # Small: maximize concave polynomial in p on the actual enlarged domain [C,1-u].
        pstar=max(C,min(1-u,(1-u)/(2-a*a/2)))
        quad=a*a*pstar*pstar/4+pstar*(1-u-pstar)
        U.append((a/2-2*m*L)*C+(1-m*L)*v-b*L+2*b*d+c*upper(v*d)+upper(quad+v*upper(C*d)+v*v/4))
    assert max(V+U)<0 and 1-m*L>=0
    return dict(width_count=n,pmin=str(C),weight=str(b),L0=str(L),large_slack_floor_1e9=int(-max(V)*10**9),small_slack_floor_1e9=int(-max(U)*10**9))

def obstruction():
    R=sp.Rational;T=sp.symbols('T',real=True);a=R(1,25);u=R(24,25*653);p=361*u;d=292*u;h=114*u+a/2;g=96*u
    psi=sp.zeros(9,1);psi[0]=19;psi[4]=16;psi[8]=6;vv=psi*psi.T
    W=sp.Matrix(9,9,lambda i,j:u*vv[3*(i//3)+j%3,3*(j//3)+i%3]);W[2,2]=W[6,6]=a/2
    for i,j in product([2,6],[5,7]):W[i,j]=W[j,i]=T/2
    assert W[2,2]*W[5,5]-W[2,5]**2==-T*T/4
    P=list(combinations(range(9),2));D=sp.Matrix(36,36,lambda i,j:W.extract(P[i],P[j]).det());A=sp.zeros(36)
    for j,(x,y) in enumerate(P):
        q,r=3*(y//3)+x%3,3*(x//3)+y%3;A[P.index(tuple(sorted([q,r]))),j]=1 if q<r else -1
    assert A.T==A and A*A==sp.eye(36)
    O=D+A*D*A;delta=1-sp.trace(W*W);excess=sp.expand(sp.trace(O*O)-2*delta**2)
    assert sp.expand(excess-sp.sympify(ref['checks']['obstruction']['excess'],locals={'E':T*T}))==0
    small=sp.Rational(1585,1000)-921*u
    assert small>h>g and (small-h)*(small-g)>R(1,400)
    E=sp.symbols('E');ex=excess.subs(T**2,E);assert ex.subs(E,R(1,400))>0 and min(sp.diff(ex,E).subs(E,k) for k in [0,a*d])>4
    # Entire family also fails filter stationarity for a maximizing violation:
    # Q contains 00, sym01, 11 and the upper eigenvector of the hybrid block.
    # H-weight q in that eigenvector satisfies q*lambda<=h by PSD.
    assert h*g>a*d and (256*u-h)**2>a*d and 256*u>h and p>304*u>256*u
    gap=R(1585,1000)*(2*p+a)-(2*p+304*u+h);assert gap>R(49,1000)
    return dict(excess=str(ex),conditional_minor='-T^2/4',maximizer_stationarity_gap_lower=str(gap))

def window():
    # Sharpness accumulation: rank-four PT extremizer mixed with I_9/9.
    lo,hi=F('1.585043243313016'),F('1.585043243313017')
    def anchor(x):return 1/(1+1/(4*(x-1)**2)+1/(4*x*x))
    assert anchor(lo)>F('.546') and anchor(hi)<F('.547')
    assert F('.9')*anchor(lo)>F('.45')
    e=sp.symbols('e');delta=1-((1-e)**2+2*(1-e)*e/9+e**2/9)
    assert sp.expand(delta-8*e*(2-e)/9)==0
    # Scalar stationarity envelopes have nontrivial slack even at W4 (T=2,r=1,J=0).
    # At optimum h=ab+ac, CS bound sqrt(2pd)=a sqrt(2(b^2+c^2)) > h.
    ratio=1/(2*(lo-1))+1/(2*lo)
    slack=lower(2*anchor(hi)*(1-anchor(hi)))-anchor(hi)*ratio
    assert slack>F('.05')
    return dict(mixed_epsilon_upper='1/10',sharp_p_interval=['.546','.547'],h_slack_floor_1e6=int(slack*10**6))

if __name__=='__main__':
    print(json.dumps(dict(replay=replay(),PD=certificates(),alpha0=small_alpha(),filter=stationary(),improved_filter=stationary(F('.644'),F('.438'),F('1.58504')),fake=obstruction(),window=window()),separators=(',',':')))
