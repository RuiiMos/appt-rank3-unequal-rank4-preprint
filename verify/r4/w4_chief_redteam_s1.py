"""Independent referee checks for the dominant cone and ordered simplex.
Run python -B w4_chief_redteam_s1.py. Read-only except for stdout.
"""
from fractions import Fraction as R
from pathlib import Path
from math import isqrt
from collections import Counter
import json,sys,hashlib,subprocess,runpy
import sympy as sp
if not __debug__:raise RuntimeError('Assertions required')
prior=Path(__file__).resolve().parent.parent/'r3'
src=prior/'s1_unequal_r3_check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='f127579c61b8858f4fc424ad035b2c2987cac5acbf390d535c71aece124d39e7'
replayed=json.loads(subprocess.check_output([sys.executable,'-B',str(src)]))
assert replayed==json.loads((prior/'s1_unequal_r3_attack.json').read_text('utf8'))['checks']
result={'S1_replay':replayed}
# Record S1's exact leaf partition. Check every leaf by independent bounds:
# use a 10^-18 enclosure, direct squared comparisons instead of the original
# floating-root-free endpoint rules, and the monotone lower u(1-u).
s1=runpy.run_path(str(src));leaves=[]
def visit(l,h,d):
    key=s1['cell'](l,h)
    if key=='refine':
        assert d<13
        visit(l,(l+h)/2,d+1);visit((l+h)/2,h,d+1)
    else:leaves.append((l,h,d,key))
visit(R(1,16),R(1,2),0)
assert len(leaves)==451 and leaves[0][0]==R(1,16) and leaves[-1][1]==R(1,2)
assert all(l[1]==r[0] for l,r in zip(leaves,leaves[1:]))
assert sum(h-l for l,h,_,_ in leaves)==R(7,16)
N=10**18
def down(q):
    assert q>=0;i=isqrt((q*N**2).numerator//(q*N**2).denominator)
    assert R(i,N)**2<=q<R(i+1,N)**2
    return R(i,N)
def up(q):return down(q)+R(1,N)
B=R(11,20);rt=up(R(2));assert 1-B**2>R(25,36) and (1+B**2/4)**2<R(5,4)
assert B*R(7,6)+R(1,3)==R(39,40) and rt*B<1
assert R(8,25)<4*R(2,5)*R(33,100)
U=R(1,16);X0=1-U;K=2*R(1,4)**2/(X0*(X0-R(1,4))**2)
assert X0**3>U and 2*up(U*X0)<R(1,2) and K==R(512,1815)
assert 1+R(5,4)*K/(1+down(1-K*U))<R(6,5)
assert R(1,4)<R(8,25) and R(6,5)<R(34,25)
assert X0-R(6,5)*U-up(R(6,5)*U)>R(33,100)
assert 1-2*R(6,5)**2*U/X0>R(2,5) and X0>((rt+R(3,4))*R(6,5))**2*U
stats=Counter();slacks={}
def strict(key,z):
    assert z>0,(key,z)
    slacks[key]=min(slacks.get(key,1),z)
for l,h,d,label in leaves:
    stats[label]+=1
    xl=1-h;xu=1-l
    # min_beta(u/beta+(1-u)beta/4) over 0<beta<=B is increasing in u.
    v=down(l*xu) if 4*l<=xu*B*B else l/B+xu*B/4
    low=xl*xl+v*v;w=xl*v
    assert low>=R(4,5)
    if label=='wedge':
        strict('reject',w*w-low*(1-low));continue
    assert label=='survive'
    # If the tighter interval rejects, it has no feasible point.
    if low>1 or w*w>low*(1-low):stats['survive_also_rejected']+=1;continue
    assert w>1-low
    disc=(2*w-low)**2-4*(w*w-low*(1-low));assert disc>=0
    de=(2*w-low+up(disc))/2
    assert de>0 and de>=w-low/2 and (w-de)**2>=low*(1-low-de)
    ga=up(1-low);assert ga<xl
    chi=2*(de/(v*(xl-ga)))**2;assert chi<1
    q=h+(xu+ga)*(1-down(1-chi));assert q<R(1,2)
    assert h<=R(151,1000)
    strict('delta/u',R(8,25)-de/l);strict('q/u',R(34,25)-q/l)
    strict('x-M',xl-q-up(q*(1-q))-R(33,100))
    strict('PS/u',1-2*q*q/(l*xu)-R(2,5));strict('S',v-(rt+R(3,4))*q)
assert stats['survive']==414 and stats['wedge']==37
result['independent_cover']={'grid':N,'cells':len(leaves),'stats':dict(stats),'depth':max(a[2] for a in leaves),'slacks_floor_1e9':{k:int(v*10**9) for k,v in slacks.items()},'partition_sha256':hashlib.sha256(str(leaves).encode()).hexdigest()}
# Audit the original interval bounds themselves on every leaf, including
# survivors which the sharper independent pass rejected.
for l,h,d,label in leaves:
    bot,top=s1['bot'],s1['top'];x=1-h
    v=bot(x*l)
    if 4*l>=B*B*(1-l):v=max(v,l/B+(1-l)*B/4)
    A=x*x+v*v;w=x*v;assert R(4,5)<=A<=1
    if label=='wedge':assert w*w>A*(1-A);continue
    de=w-A/2+top(A*A/4-A*(w+A-1));ga=top(1-A)
    assert ga**2>=1-A and x>ga and de>0 and de>=w-A/2 and (w-de)**2>=A*(1-A-de)
    chi=2*de**2/(v*(x-ga))**2;assert chi<1
    q=h+(1-l+ga)*chi/(1+bot(1-chi));assert h<=R('.151') and q<R('.5')
    assert (x-q-R('.33'))>0 and (x-q-R('.33'))**2>q*(1-q)
    assert de<R('.32')*l and q<R('1.36')*l and 2*q*q<R('.6')*x*l
    assert v>R('.75')*q and (v-R('.75')*q)**2>2*q*q
# Algebraic checks for the wedge envelope and branch geometry.
u,x,g,w,A,D,k,c,b,s,t=sp.symbols('u x g w A D k c b s t',real=True)
def zero(z):assert sp.simplify(z)==0,z
zero(((x*s-D)**2-x*(1-x-D)-(D*x*(1-2*s)+D**2-x*(1+x)*u**2)).expand().subs(s**2,x*u).subs(x,1-u))
zero(2*(1-t)*(1-c)-(1-t*t-c*c)-(c-(1-t))**2)
zero((w-D)**2-A*(1-A-D)-((D-w+A/2)**2-A**2/4+A*(w+A-1)))
zero((b*b/(1-c)-c*c/(1-b))*(1-c)*(1-b)-(b-c)*(b+c-b*b-b*c-c*c))
zero((b+c-b*b-b*c-c*c)-((b+c)*(1-b-c)+b*c))
zero(1-(1-k*k*(1-c))-k*k*(1-c))
a=1-k*k*(1-c);bb=2*k*(1-c);low=1-1/(k*k+2*k);ridge=4*k*k/(1+4*k*k);bc=2*k/(1+2*k)
zero(a+bb*k+c*k*k-(1+k*k));zero(a-bb-(1-(k*k+2*k)*(1-c)))
zero(bb-c-(2*k-(2*k+1)*c));zero(4*(1-a)-bb**2-c**2-c*(4*k*k-(4*k*k+1)*c))
zero(ridge-bc-2*k*(2*k-1)/((1+4*k*k)*(1+2*k)))
zero(bc-low-(1-k*k)/((1+2*k)*(k*k+2*k)))
zero(ridge-low-(1+3*k*k-2*k)/((1+4*k*k)*(k*k+2*k)))
zero((a-bb).subs(c,low));zero((bb-c).subs(c,bc))
zero((bb**2+c**2-c).subs(c,ridge));zero((bb**2+c**2).diff(c)-2*(1+4*k*k)*(c-ridge))
zero((1+4*k*k)*(ridge-sp.Rational(121,400))-(1116*k*k-121)/400)
zero(6*(a-c)-bb-2*(1-c)*(3-3*k*k-k))
assert sp.Rational(121,1116)<(sp.sqrt(2)-1)**2<sp.Rational(1,4)<((sp.sqrt(37)-1)/6)**2<1
assert (2*(sp.sqrt(2)-1))**2>sp.Rational(1,2)
result['algebra']='PASS'
# Grid rational checks of the ruled faces. No matrix sampling as proof.
count=0
for i in range(121):
    k0=R(i,120);l=0 if not i else max(0,1-1/(k0*k0+2*k0));bcu=2*k0/(1+2*k0);cu=min(bcu,4*k0*k0/(1+4*k0*k0))
    assert 0<=l<=cu<=bcu<1
    for end in [cu,bcu]:
        for f in [R(0),R(1,7),R(2,3),R(1)]:
            c0=l+(end-l)*f;a0=1-k0*k0*(1-c0);b0=2*k0*(1-c0)
            assert 1>=a0>=b0>=c0>=0 and 4*(1-a0)*(1-c0)==b0*b0
            assert (4*(1-a0)>=b0*b0+c0*c0)==(c0<=cu)
            assert a0+b0*k0+c0*k0*k0==1+k0*k0
            count+=1
result['ordered_segment_controls']=count
# Rectangular complex operator tests: distinct local dimensions, nonreal
# vectors, partial-transpose covariance, simultaneous phase choices.
I=sp.I;kron=sp.kronecker_product
def checkzero(M):assert M.applyfunc(sp.expand).is_zero_matrix
m,n=2,3;N=m*n
psi=sp.Matrix([1+I,2,I,3,1-2*I,2+I]);psi/=sp.sqrt((psi.H*psi)[0]);rho=psi*psi.H
T=(kron(psi,sp.eye(N))-kron(sp.eye(N),psi))/sp.sqrt(2)
RA=sp.Matrix(N*N,N*N,lambda r,s:int((s//N,s%N)==((r%N)//n*n+(r//N)%n,(r//N)//n*n+r%n)))
A=sp.Matrix(m,m,lambda i,j:sum(rho[i*n+r,j*n+r] for r in range(n)))
B0=sp.Matrix(n,n,lambda i,j:sum(rho[r*n+i,r*n+j] for r in range(m)))
checkzero(T.H*RA*T-kron(A,sp.eye(n))+kron(sp.eye(m),B0));checkzero(T.H*T-sp.eye(N)+rho)
C=sp.Matrix([[1+I,2-I,4*I],[-I,1+I,2-I]])
Z=sp.Matrix([[1,2*I,3-I],[I,2,1-2*I]])
U=sp.Matrix([[1,I],[I,1]])/sp.sqrt(2);V=sp.Matrix([[1,I,0],[I,1,0],[0,0,sp.sqrt(2)]])/sp.sqrt(2)
checkzero(U.H*U-sp.eye(2));checkzero(V.H*V-sp.eye(3))
Ct=U.H*C*V;Zt=U.T*Z*V
checkzero(Ct*Ct.H-U.H*C*C.H*U);checkzero((Zt*Zt.H).conjugate()-U.H*(Z*Z.H).conjugate()*U)
assert not (Zt-U.H*Z*V).applyfunc(sp.expand).is_zero_matrix
r0=(3+4*I)/5;s0=(5-12*I)/13;C0=-s0*sp.conjugate(r0);Z0=-s0*r0
zero(sp.conjugate(s0)*r0*C0+sp.conjugate(s0*r0)*Z0+2)
# For pointwise product coordinates corner inequality is precisely BP of the residual.
def pt(M):return sp.Matrix(N,N,lambda i,j:M[(i//n)*n+j%n,(j//n)*n+i%n])
vec=sp.Matrix(list(C));R0=kron(U,V);vec2=sp.Matrix(list(Ct))
checkzero(pt(vec2*vec2.H)-R0.H*pt(vec*vec.H)*R0)
for i in range(m):
    for j in range(n):zero(pt(vec2*vec2.H)[i*n+j,i*n+j]-Ct[i,j]*sp.conjugate(Ct[i,j]))
# Lopsided rank one C,Z: complex row energies equal only with the bar on Z.
Cr=sp.Matrix([[1,0],[I,0]]);Zr=sp.Matrix([[1,0],[-I,0]])
checkzero(Cr*Cr.H-(Zr*Zr.H).conjugate());assert not (Cr*Cr.H-Zr*Zr.H).is_zero_matrix
# Every corner minor equals -Z_j conj(C_k) regardless of the interior block.
block=sp.Matrix([[0,1+I,1-I,2*I],[2,0,2,I],[3*I,2-I,1,4],[1,0,-I,0]])
corner=sum(sp.expand(block.extract([0,i],[0,j]).det()*sp.conjugate(block.extract([0,i],[0,j]).det())) for i in range(1,4) for j in range(1,4))
zero(corner-sum(sp.Abs(block[0,j])**2 for j in range(1,4))*sum(sp.Abs(block[i,0])**2 for i in range(1,4)))
# Independent exact Gram/compression, affine vertex, and normalized boundary controls.
G=sp.Matrix([[1+I,2],[3,1-I],[I,1],[1,2-I],[2+I,1-I],[1,1+I],[3,2]])
G[:,1]=G[:,1]-G[:,0]*(G[:,0].H*G[:,1])[0]/(G[:,0].H*G[:,0])[0]
G=G.applyfunc(sp.expand)
U=G[:2,:].H*G[:2,:];V=G[2:4,:].H*G[2:4,:];Y=G*G.H
zero(sp.trace((U+V)**2-(U-V)**2)-4*sp.trace(Y[:2,2:4]*Y[2:4,:2]))
zero(sp.trace((G.H*G)*(U+V)-(U+V)**2)-sp.trace(Y[:4,4:]*Y[4:,:4]))
R0=sp.Matrix([[1,I,0],[-I,2,1],[0,1,-1]])/10;Z0=sp.Matrix([[1+I,2,-I]])/50
X=sp.Rational(4,5);M=sp.Rational(1,2);p0=X-(Z0*(X*sp.eye(3)-R0).inv()*Z0.H)[0]
assert (M*sp.eye(3)-R0).is_positive_definite and (X-p0).expand().is_nonnegative
assert (X-p0).expand()<sp.expand((Z0*Z0.H)[0]/(X-M))
z0=sp.Matrix.vstack(sp.Matrix([1]),(X*sp.eye(3)-R0).inv()*Z0.H)
W=sp.Matrix.vstack(sp.Matrix.hstack(sp.Matrix([[p0]]),Z0),sp.Matrix.hstack(Z0.H,R0))
checkzero(W*z0-X*z0)
# c=0 breaks the unrestricted B>=A -> beta<=1/sqrt(2) inference.
b0=R(4,5);a0=1-b0*b0/4
assert a0==R(21,25) and a0>=b0 and b0*b0>R(1,2)
assert b0*b0==4*(1-a0)
# d=2: B can exceed one while A=1, so do not impose the star test there.
assert R(1,3)**2+R(1,3)**2>4*(1-R(23,24))
assert R(1,3)**2==4*(1-R(23,24))*(1-R(1,3))
result['exception_controls']=['(21/25,4/5,0):A=B=1,beta>1/sqrt2','d=2:(23/24,1/3,1/3):A=1<B']
result['complex']='PASS' 
print(json.dumps(result,separators=(',',':')))
