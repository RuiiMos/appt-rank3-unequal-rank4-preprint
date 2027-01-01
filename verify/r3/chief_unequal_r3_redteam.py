"""Independent rational verifier for S2 cone C=25 and widened cone C=6.
Run python -B chief_unequal_r3_redteam.py. No source files are modified.
All inequalities checked here are integer/rational; numerical trials are separate.
"""
import hashlib, json, math, subprocess, sys
from pathlib import Path
from fractions import Fraction as F
import sympy as sp
if not __debug__:raise RuntimeError('Do not disable assertions')
root=Path(__file__).resolve().parent
src=root.parent/'r2/s2r2_cone.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='34c27664194d24839bb3938589bf43a69239ae112e22ba43f6c483c5080b6334'
replay=subprocess.run([sys.executable,'-ISB',str(src)],capture_output=True,text=True,check=True)
assert replay.stdout.splitlines()==['252000 133337','LDL_and_cone_and_K4_ok']
report={'s2_replay':replay.stdout.strip().splitlines()}
def pos(M):
    dd=[sp.factor(M[:i,:i].det()) for i in range(1,M.rows+1)]
    assert all(a>0 for a in dd);return list(map(str,dd))
def columns(k,L,part):
    p=max(k,max(part));G=sp.Matrix([[int(i<x) for i in range(p)] for x in part]);c=sp.Matrix([int(i<k) for i in range(p)])
    return (L*sp.eye(p)-sp.diag(*c)/2+c*c.T/2-G.T*G/(4*L)),c
L=sp.Rational('1.733');assert L**2>3
report['PD3']={}
for part in ((2,1),(1,1,1)):
    M,c=columns(3,L,part);out=[pos(M-L*c*c.T/sp.Rational('1.48')**2)]
    # At any interior weight, normalized by sum=1, the quadratic form
    # being subtracted is convex, so checking the three vertices suffices.
    for v in (sp.Matrix([1,1,1]),sp.Matrix([7,6,6]),sp.Matrix([6,6,5])):
        out.append(pos(M-4*L*v*v.T/sum(v)**2))
    report['PD3'][str(part)]=out
P4=list(sp.utilities.iterables.partitions(6));assert len(P4)==11
L=sp.Rational('2.45');assert L**2>6
for block in P4:
    part=[i for i,h in block.items() for _ in range(h)];M,c=columns(4,L,part);pos(M-L*c*c.T/sp.Rational('1.69')**2)
report['K4_PD_partitions']=len(P4)
r=sp.Symbol('r');M=sp.Matrix([[2,1,1],[1,2,0],[1,0,0]])/2
assert sp.expand(4*M.charpoly(r).as_expr())==4*r**3-8*r**2+2*r+1
poly=sp.Poly(r**3+2*r**2-8*r+4,r);lo=sp.Rational('0.6308976138151446061773798617268509173202525202811832519494989597191590');hi=lo+sp.Rational(1,10**70)
assert poly.count_roots(0,lo)==0 and poly.count_roots(lo,hi)==1 and poly.count_roots(hi,1)==0
assert poly.eval(1/sp.Rational('1.585043243313016'))<0<poly.eval(1/sp.Rational('1.585043243313017'))
report['rank4_t_interval']=[str(lo),str(hi)]
# Polynomial identities: independent expansions in the true trace variables.
x,y,z,m,T,k,q,a,delta,xi,xj,s,D,tau,n=sp.symbols('x y z m T k q a delta xi xj s D tau n')
Q=x+z-1;dy=y-m;l=x+y+z-m-1;M=2*x/q-2;h=k*x-y;deep=1-x*x-y*y-z*z-m*m-T*T
assert sp.expand(x*((1-k*k*q)*x+2*k*q*y+(1-q)*z-1)/q-(x*Q/q-h*h-x*z+y*y))==0
assert sp.expand(deep-M*l-(2*y-M)*dy+2*h*h+Q**2+dy**2+T**2+2*x*((1-k*k*q)*x+2*k*q*y+(1-q)*z-1)/q)==0
assert sp.expand(x*y+x*z+y*z-(x+y+z)*m-(deep/2+l+l*l/2+T*T/2))==0
r0=s*s/3-n*n/2-s*(sp.Rational(1,2)-D);de=1-s*s/3-n*n-(sp.Rational(1,2)-D)**2-T*T
assert sp.expand((r0-sp.Rational(3,2)*de).subs(s,sp.Rational(3,2)-tau)-(n*n+3*D**2/2+3*T**2/2-(2+D)*tau+5*tau**2/6))==0
assert sp.expand((de-r0/sp.sqrt(3)).subs(s,sp.Rational(3,2)-tau)-(D*(1-sp.sqrt(3)/2-D)-T*T-(1-1/(2*sp.sqrt(3)))*n*n+(1+(sp.Rational(1,2)+D)/sp.sqrt(3))*tau-(1+1/sp.sqrt(3))*tau*tau/3))==0
# Shift squared inside by a/3; cost per ordered cross, after row sums.
assert sp.expand(2*(xi+xj)**2-4*a*xi/3+a*a/9-2*((xi+xj)**2-2*a*xi/3+a*a/18))==0
report['algebra']='PASS'
assert F('.817')**2>F(2,3) and F('.409')**2>F(1,6)
assert F(17,12)**2>2 and (2*F(17,12)-1)**2>3
assert F('1.04')**2+2<(2*F('1.48')-F('1.04'))**2
assert 2*F('1.04')**2<F('1.48')**2
assert F('.245')*(1+F('1.014'))<F(1,2) and F('1.014')**2>=1+F(1,36)
assert F('.817')**2/(4*F('.245'))*F(18,17)<F('.722')
assert F('.817')*F('.1')>2*F('.245')/6 and F('.817')*F(3,17)<F('.1442') and F('.245')/34>F('.0072')
assert F('.722')*F('.1')**2==F('.1442')*F('.1')-F('.0072')
assert F('.865')**2<F(3,4) and F('.29')**2*12>1 and F('.6')**2*3>1
for q0,nh,th,dh in [('.034','.14','.09','.16'),('.1442','.35','.16','.24')]:
    nh,th,dh=map(F,[nh,th,dh]);B=F('1.6')*F(q0);R=F('.135');H=F('.71')
    assert H*nh*nh>B*nh+R*R/4 and 2*H*nh>B
    assert R*R/4+B*B/(4*H)<th*th and dh*(R-dh)+B*B/(4*H)<0
    assert F('.5')-(F('.817')+F(q0)/3)*nh>th and F('.5')-dh>th
u=F('0.04');assert u*F('.817')/(1-u/3)<F('.034')
assert F('.96')**2+2*u*F('.96')<1
assert F('.5')+F('.817')*F('.14')<F('.615') and F('.5')-(F('.817')+F('.034')/3)*F('.14')>F('.38')
assert F('2.6')-(F('.615')**2+F('.615')*F('.09'))*F('.8')>F('2.1')
assert F('2.16')*F('.034')<F('.074') and F('.074')**2/6<F('.031')**2 and F('.074')**2/F('.8')<F('.0069')
assert F('1.5')-F('.034')*F('.074')>F('1.497')
assert F('.5')+F('.817')*F('.074')<F('.561') and F('1.497')/3-F('.817')*F('.074')>F('.438')
assert (F('1.497')-F('.561'))/2==F('.468') and F('.468')*F('.5')>F('.5')*F('.031')
assert F('.96')**2+2*F('.96')-2>F('.84') and 6*F('.561')-2==F('1.366')
assert 6-2*(1+F('.468'))/F('.561')<F('.77') and (2*F('.561')-F('.84'))/F('.5')<F('.77')
assert F('.23')/F('1.366')>F('.16') and (F('.438')**2-F('.561')*F('.031'))**2*33>1
assert 33*F('.0069')**2<F('.0016') and 33*F('.0069')<F('.228')
assert 2*F('.66')-(F('.561')**2+F('.561')*F('.031'))*F('.228')>F('1.24')
for el,xx,upper in [(F('.1'),F('.1'),F('2.1')),(F('.0016'),F('.001'),F('1.11'))]:
    assert 5*xx-F(5,4)*xx**2-xx**3/16>2*el and (upper-1)**2>12*(1-(1-xx/2)**2)
assert 5-F(5,4)*F('.1')-F('.1')**2/16>F('4.8')
report['C25_scalar']='PASS'
# Recompute every S2 interval with a different common denominator and
# determinant-style cross-multiplication, exact at both endpoints.
def original():
    N=1500000;h=N//500;U=N*N;active=0;total=0;peak=[F(0),F(0)]
    for i in range(170,250):
        m=i*h
        for j in range(70):
            n=j*h;v=n+h;S=(3*N//2-34*v//1000);a=S//3
            assert S%3==34*v%1000==817*v%1000==v%2==0
            lo=max(0,S*(a-m-h)-v*v//2);hi=max(0,3*N*(N-2*m)//4-n*n//2)
            u=a-817*v//1000;w=N-u-(N//2-a);assert w==N//2+817*v//1000
            assert 0<=lo<=hi
            for k in range(45):
                total+=1;t=k*h;d=U-a*S-m*m-n*n-t*t;B=3*d*d-lo*lo
                if d<=0 or B<0:continue
                active+=1;y=w*(t+h);p=u*u;b=u*m
                assert 3*(p-y)>hi and b>y and u>0 and w>0
                cost=min(18*(p-y)**2-12*hi*p+lo*lo,18*(b-y)**2+12*lo*b+lo*lo)
                # cost=9*C*N^4; B=3/2*B0*N^4
                assert cost>60*B and 4*cost*d>30*B*U
                for l,(num,den) in enumerate([(6*B,cost),(6*B*U,cost*d)]):
                    if num*peak[l].denominator>peak[l].numerator*den:peak[l]=F(num,den)
    assert (total,active)==(252000,133337)
    return {'cells':total,'active':active,'max_bounds_ell_then_ell_over_delta':list(map(str,peak))}
report['C25_exact']=original()
# C6. Strictly violating weights imply tau < tau_cap(v), where v is the
# upper endpoint of the standard deviation n. Work directly in fractions.
def cap(v):return F('.722')*v*v if v<=F('.1') else F('.1442')*v-F('.0072')
def ceilroot(x):
    k=10**7;j=math.isqrt(int(x*k*k));j+=int(j*j<x*k*k);assert F(j,k)**2>=x
    return F(j,k)
def small():
    cnt=0;slack=1
    for j in range(350):
        v=F(j+1,1000);n=F(j,1000);tau=cap(v);s=F('1.5')-tau;z=s/3-F('.817')*v;w=F('.5')+F('.817')*v
        D=F('.24');skip=False
        for _ in range(5):
            H=(2+D)*tau-n*n
            if H<0:skip=True;break
            d=H*F(4,3);T=ceilroot(2*H/3);Dn=min(D,tau+d/4)
            if Dn==D:break
            D=Dn
        if skip:continue
        cnt+=1;mu=F('.5')-D
        assert z>T and mu>T and z>0 and w<1 and mu>0
        assert s/3>2*F('.817')*v and F('.5')*z>F('.5')*T
        # absolute d1 by the extreme pair; d1>=0 term bounded by a concave square.
        assert 4*mu**2-14*d>(2-2*mu)*w and 0<mu<=F(1,2)
        alpha=max(2-1/w+4*d,28*d,(2-2*mu)/w+(7*d-2*mu**2)/w**2)
        assert alpha<1 and 6*w-2>0
        L=(1-alpha)/(6*w-2)
        P=min((s/3-F('.409')*v)**2,z*mu);Y=w*T;assert P>Y
        coef=1/(P-Y)**2;loss=(F('.5')+F('.409')*v)**2+Y
        assert coef*d*d<F('.24')
        margin=2*L-loss*coef*d
        assert margin>0 and margin**2>5*coef*d*d,(j,margin,float(margin**2-5*coef*d*d))
        slack=min(slack,margin**2-5*coef*d*d)
    return {'bins':350,'active':cnt,'squared_slack_floor_1e6':int(slack*10**6)}
report['C6_small']=small()
# Large-r C6 bound. Use exact scaled integers: S=numeric scale for first
# degree; U=S^2 for eigenvalue products and deficit. A=4*lo/5. Keep both
# oriented cross terms and linearly underestimate the inside squares.
def large():
    N=3*10**9;U=N*N;h=N//500;total=0;active=0;maxleak=F(0);minmargin=F(8)
    for j in range(175):
        n=j*h;v=n+h;ratio=F(v,N);ta=cap(ratio)*N;assert ta.denominator==1
        s=3*N//2-int(ta);assert s%3==0 and 817*v%1000==409*v%1000==0
        z=s//3-817*v//1000;w=N//2+817*v//1000
        p=(s//3-409*v//1000)**2;upper=(N//2+409*v//1000)**2
        for i in range(130,250):
            m=i*h;lo=max(0,s*(s//3-m-h)-v*v//2);hi=3*N*(N-2*m)//4-n*n//2
            for k in range(80):
                total+=1;t=k*h;d=U-s*s//3-m*m-n*n-t*t
                if hi<=0 or d<=0 or 3*d*d<lo*lo:continue
                active+=1;assert (s//3>=2*817*v//1000 and lo<=hi and z>t+h and m>t+h)
                # y*z >= (s/3-n/sqrt(6))^2 when n*sqrt(2/3)<=s/6.
                b=m*z;Y=w*(t+h);A=4*lo;assert 15*(p-Y)>A and b>Y
                C=min(450*(p-Y)**2-60*A*p+A*A,450*(b-Y)**2+60*A*b+A*A)
                B=450*d*d-6*A*(10*lo-A)
                # C=225*Cactual*N^4, B=225*(2*d^2-2*Aactual*(2lo-Aactual)/3)*N^4.
                assert C>0 and B>=0 and 25*B<6*C
                # ell<=B/C and ell/delta<=B*U/(C*d). Compare squared slack.
                # 2*r/delta >= max(1.5,2*lo/d).
                margin=max(3*d,4*lo)*C-2*C*d-2*(upper+Y)*B
                assert margin>0 and margin**2>20*B*C*d*d,(i,j,k)
                if B*maxleak.denominator>maxleak.numerator*C:maxleak=F(B,C)
                den=4*C*C*d*d;num=margin*margin-20*B*C*d*d
                if num*minmargin.denominator<minmargin.numerator*den:minmargin=F(num,den)
    return {'cells':total,'active':active,'max_ell_bound':str(maxleak),'squared_slack_floor_1e6':int(minmargin*10**6)}
report['C6_large']=large()
# Vertex comparisons for positivity, A>B and lower bound on M.
for aa,bb,cc in [(6,6,6),(7,6,6),(6,6,5)]:
    assert (aa+bb+cc)**2>4*(aa*aa+bb*bb)
assert 2*F(5,6)>F(7,6)**2 and F(5,6)**2+2*F(5,6)>2
# yz lower and xy upper from variance. omega upper from leakage by x0<=2ell/4.8.
f=sp.symbols('f');j=sp.symbols('j');rho=sp.symbols('rho')
assert sp.expand((f+x)*(f+y)+(f+y)*(f-x-y)+(f-x-y)*(f+x)-(3*f*f-(x*x+x*y+y*y)))==0
assert sp.expand((f+y)*(f-x-y)-(f*f-f*x+x*x-(x*x+x*y+y*y)))==0
assert sp.expand((f*f-f*x+x*x-3*x*x/4)-(f-x/2)**2)==0
# cross alpha=4lo/5 scaling; audit stationary completion in the two d1 signs.
assert sp.expand(2+2*y-2*(y+h)**2/x-4*(y+h)-(2-2*y-2*y**2/x-4*(1+y/x)*h-2*h**2/x))==0
assert sp.expand(-4*(1+y/x)*h*j-2*h*h-j*j-((2*(1+y/x)**2-1)*j*j-2*(h+(1+y/x)*j)**2))==0
assert sp.expand(4*h*j-2*h*h-j*j-(j*j-2*(h-j)**2))==0
assert sp.factor(sp.diff((2-2*m)/x+(7*delta-2*m*m)/x**2,x)-(4*m*m-14*delta-(2-2*m)*x)/x**3)==0
assert sp.expand(225*(2*(x-y)**2-4*(a/5)*x/3+(a/5)**2/9)-(450*(x-y)**2-60*a*x+a*a))==0
assert sp.expand(225*(2*delta**2-sp.Rational(2,3)*a/5*(2*r-a/5))-(450*delta**2-6*a*(10*r-a)))==0
# Complex (not merely real) APPT controls: unitary changes of both Schmidt frames.
# Exact rational unitary Householder and rational unit Schmidt vector, 3x4.
def reflector(z):
    z=sp.Matrix(z);return sp.eye(len(z))-2*z*z.H/(z.H*z)[0]
I=sp.I;A=reflector([1,1+I,2-I]);B=reflector([1,-I,2+I,1-I]);K=sp.kronecker_product(A,B);KC=sp.kronecker_product(A,B.conjugate())
psi=sp.zeros(12,1);coeff=[sp.Rational(t,7) for t in [6,3,2]]
for i,t in enumerate(coeff):psi[4*i+i]=t
P=psi*psi.H
pt=lambda X:sp.Matrix(12,12,lambda i,j:X[4*(i//4)+j%4,4*(j//4)+i%4])
def eq0(X):assert X.applyfunc(sp.expand).is_zero_matrix
W=pt(P);Wc=pt(K*P*K.H);eq0(Wc-KC*W*KC.H);eq0(pt(Wc)-K*P*K.H)
assert Wc[0,1].expand().as_real_imag()[1]!=0 and (Wc.trace()-1).expand()==0
values=sorted([val for val,cnt in W.eigenvals().items() for _ in range(cnt)],reverse=True)
assert values[:4]==[F(36,49),F(18,49),F(12,49),F(9,49)] and sum(v*v for v in values)==1
# Exact check of phase completion identity on a 3-dimensional Schmidt vector.
P9=sp.zeros(9,9);A9=sp.zeros(9,9);target=sp.zeros(9,9)
for i in range(3):
    for j in range(3):
        P9[4*i,4*j]=coeff[i]*coeff[j]
        if i!=j:target[3*i+j,3*i+j]=coeff[i]*coeff[j]
for i in range(4):
    for j in range(4):
        a=sp.Matrix([sp.sqrt(coeff[0]),I**i*sp.sqrt(coeff[1]),I**j*sp.sqrt(coeff[2])]);b=sp.kronecker_product(a,a.conjugate());A9+=b*b.H/16
eq0(A9-P9-target);assert all(v<=F(1,2) for v in target.diagonal())
report['complex_exact']=['PT_COMPLEX_LOCAL_UNITARY_COVARIANCE_3x4','SCHMIDT_6_3_2_OVER_7','PHASE_COMPLETION_3x3']
report['rank4_t_decimal_floor70']=str(int(lo*10**70)).zfill(70)
report['result']='PASS'
print(json.dumps(report,separators=(',',':')))
