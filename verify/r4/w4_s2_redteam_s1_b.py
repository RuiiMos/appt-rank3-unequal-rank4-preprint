"""Independent S2 audit: integer degree-aware matching, rational anchor, seam checks.
Run python -B w4_s2_redteam_s1_b.py. No file writes or floating point.
"""
import sys,json,hashlib,subprocess
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
if not __debug__:raise RuntimeError('assertions required')
root=Path(__file__).resolve().parent
N=3*10**14

def ceildiv(a,b):
    assert b>0
    return (a+b-1)//b

def replay():
    R=json.loads((root/'w4_s1_b_branch.json').read_text(encoding='utf8'))
    F=root/'w4_s1_b_branch_check.py';assert hashlib.sha256(F.read_bytes()).hexdigest()==R['script_sha256']
    J=json.loads(subprocess.check_output([sys.executable,'-B',str(F)]));assert J==R['checks']
    E=json.loads((root/'w4_s2_c6_audit_and_edges.json').read_text(encoding='utf8'))
    F=root/'w4_s2_edges_check.py';assert hashlib.sha256(F.read_bytes()).hexdigest()==E['script_sha256']
    K=json.loads(subprocess.check_output([sys.executable,'-B',str(F)]));assert K==E['checks']
    return dict(s1_sha=R['script_sha256'],s1_result=J,s2_sha=E['script_sha256'],s2_result=K['result'])

def partition(bounds,proof):
    # Midpoint bisection on the widest interval; in case of ties split rightmost.
    # Endpoints are integers. Verify total leaf volume equals root volume.
    def volume(b):
        r=1
        for l,h in b:r*=max(1,h-l)
        return r
    hist=Counter();depth=0;vol=0;stack=[(bounds,0)]
    while stack:
        box,d=stack.pop();ok=proof(*box)
        if ok:
            hist[ok]+=1;vol+=volume(box);depth=max(d,depth);continue
        k=max((hi-lo,i) for i,(lo,hi) in enumerate(box))[1]
        l,r=box[k];m=(l+r+1)//2
        assert d<72 and l<m<r,box
        for part in ((l,m),(m,r)):stack.append((box[:k]+[part]+box[k+1:],d+1))
    assert vol==volume(bounds)
    return dict(leaves=sum(hist.values()),hist=dict(hist),depth=depth,closed_volume_ok=True)

def match(u,*args):
    # Lowercase x lower, X upper. Quantities v and D retain scale N^2.
    u,U=u;x=N-U;X=N-u;v=x*u
    if 9*u>=N:v=max(v,(N+7*u)**2//32)
    assert x>0 and v>0
    if len(args)==1:
        g,G=args[0];D=N*N-x*x-v-g*g
        if D<0:return 'HS'
        if x*x*v>(D+X*G)**2:return 'M_match'
        if x<=G:return
        # chi >= delta^2/(h X_norm^2) whenever h,X_norm are replaced by lower bounds
        chi=max(ceildiv(2*N*D*D,v*x*x),ceildiv(N*D*D*(x*x+2*G*G),v*x*x*(x-G)**2))
    else:
        (y,Y),(g,G)=args
        if y>X or 2*Y*Y<v:return 'order'
        z=max(isqrt(max(0,v-Y*Y)),min(2*u,(u*(N+3*u)-Y*Y)//(4*u)))
        Z=min(Y,N//2+U-y)
        if Z<z:return 'z'
        v=max(v,y*y+z*z);D=N*N-x*x-v-g*g
        if D<0:return 'HS'
        aa=x*max(y-G,0);bb=max(0,x*z-Y*G);ee=y*max(x-G,0)
        cost=aa*aa+bb*bb
        if D*D<cost:return 'S_match'
        if ee*ee+bb*bb==0:return
        chi=ceildiv(N*D*D,ee*ee+bb*bb)
        high=(X*max(0,Y-g))**2+max(0,X*Z-y*g)**2
        if high<ee*ee:chi=min(chi,ceildiv(N*(D*D-cost),ee*ee-high))
    if chi>=N or 20*D>9*N*u or 10*D>N*N:return
    q=U+ceildiv((X+G)*chi,N+isqrt(N*(N-chi)))
    if 25*q>8*N:return
    rem=2500*(v-q*q)-121*q*N
    if rem>=0 and rem*rem>=1100**2*q**3*N:return 'anchor'

def down(x):
    x=Q(x);assert x>=0;T=10**18
    return Q(isqrt(x.numerator*T*T//x.denominator),T)

def up(x):
    y=down(x)
    return y if y*y==x else y+Q(1,10**18)

def anchor(name):
    # This separate implementation works entirely over rational numbers, except
    # root enclosures via round-down or round-up with denominator 10^18.
    edge=name.startswith('edge')
    bmax=Q('.533') if edge else Q('.46') if name=='Bsmall' else Q('.5')
    amax=Q('.875') if edge else Q(1) if name=='Bsmall' else Q('.925')
    def check(qbox,abox,fbox):
        (q,Qh),(a,A),(f,F)=[(Q(i,N),Q(j,N)) for i,j in (qbox,abox,fbox)]
        p,P=1-Qh,1-q;D=1-A;d=Qh*(1-a);alpha=A*Qh;T=up(P*d)
        H=Q('.225') if q==0 else min(Q('.225'),1/(20*q))
        zz=(H-a*(p-T-alpha/4))/Q('1.26')
        if zz<0:return 'alpha'
        gap=p-T-3*alpha/2
        if D<=0 or gap<=0:return
        den=p-d-alpha*d/gap
        if den<=0:return
        if name=='edge_eta':
            if q*(1-zz**2/den)>=Q('0.165'):return 'eta'
            return
        k=amax/den;U=down(p*D)
        if U<=0:return
        C=(1-Qh/p-k*zz**2)/(up(P*(1-a))+A*up(Qh)/2)
        if C<=0:return
        err=k*zz/C+A*up(Qh*k/(2*C*U))
        if err>=1:return
        r,R=down(1-F*F),up(1-f*f)
        if not r:return
        cap=1/(2*(1+r)*(1-err));V=k*alpha*cap**2*F**2;v=V*F**2
        if v>=Q(1,2):return
        Pl=(Q(1,2)-v)/R;Pu=min(bmax/r,bmax*up(2))
        if Pu<Pl:return 'P'
        j0=max(0,Q(1,2)-(0 if edge else v)-up(bmax*v))**2
        if not j0:return
        if q and Pl>bmax*up(P/(q*D))/2+up(v*bmax*A/D):return 'Young'
        Jf=bmax*V*F+Pu*max(0,bmax-f*Pl)
        if a*j0>(1-a)*F*Jf:return 'J'
        H=A*up(Qh)/U;Hf=up(d/p)*Jf/j0
        if f:Hf=min(Hf,H/f)
        H=min(H,F*Hf)
        rem=1-Hf-2*up(V*H/Pl)
        if rem>0 and V*bmax<j0*rem**2:return 'gap'
    qb=(N//5,8*N//25) if name=='edge_eta' else (0,N//5 if edge else 8*N//25)
    return partition([qb,(0,N),(0,0 if name=='edge_eta' else isqrt(N*N//2)+1)],check)

def independent():
    return dict(multi=partition([(N//16,2*N//3),(0,N//2)],match),
                single=partition([(N//16,2*N//3),(0,N),(0,N//2)],match),
                **{s:anchor(s) for s in ['Blarge','Bsmall','edge_eta','edge']})

def algebra_and_seams():
    import sympy as sp
    def exact(e):assert sp.simplify(e)==0,e
    a,b,c,k,p,u,x,y,r,l,g,al,d,G,P,j,f,R,q,z,v,s,Z,t=sp.symbols('a b c k p u x y r l g al d G P j f R q z v s Z t',positive=True)
    # Closed domains in normalized support coordinates and common root.
    aa=1-k*k*(1-c);bb=2*k*(1-c)
    exact(aa+bb*k+c*k*k-(1+k*k))
    exact(aa-bb-(1-(1-c)*(k*k+2*k)))
    exact(bb-c-(2*k-c*(1+2*k)))
    exact(4*(1-aa)-(bb**2+c**2)-c*(4*k*k-(1+4*k*k)*c))
    exact((1-c)*(b*b+c*c)-b*b-c*(c*(1-c)-b*b))
    ridge=4*k*k/(1+4*k*k);upper=2*k/(1+2*k)
    exact((upper-ridge)*(1+2*k)*(1+4*k*k)-2*k*(1-2*k))
    exact((bb**2+c**2-c).subs(c,ridge))
    exact((aa-bb).subs(c,1-1/(k*k+2*k)))
    ae=1-k*k/(1+2*k);be=upper
    exact(bb.subs(c,be)-be);exact(aa.subs(c,be)-ae)
    exact(1-ae-be**2/(4*(1-be)))
    exact((u+x*(1-ae))/(sp.sqrt(2)*be)-(2*u+u/k+k*x)/(2*sp.sqrt(2)))
    assert Q(57,107)<Q(533,1000) and Q(33,167)<Q(1,4)
    assert ae.subs(k,sp.Rational(1,2))==sp.Rational(7,8) and be.subs(k,sp.Rational(1,2))==sp.Rational(1,2)
    assert Q('0.835')==Q(167,200) and Q('.57')==Q(57,100)
    # beta=.55 split: remove the prior small-beta theorem if desired.
    B=Q(11,20)**2
    assert B<Q('.46') and B*(1-B)<Q('.46')**2 and 1-B/4<Q('.925')
    assert (1+Q(1,8))**(-2)==Q(64,81)>Q(3,4)
    exact(u*l+x*(1+r*r)/(4*l)-r*y-(u+x/4-y*y/(4*u))-((u*r-y/2)**2/u+(l-1-r*r)*(u-x/(4*l))))
    # Birkhoff sorted two-target costs, S positive-part estimate and M h inequality.
    exact((a-d)**2+(b-c)**2-(a-c)**2-(b-d)**2-2*(a-b)*(c-d))
    exact(2*(x*x+y*y)-(x+y)**2-(x-y)**2)
    # Small u and squared gap constants, checked strictly outwards.
    X=Q(15,16);U=1-X;C=Q(1,8)/(X*(X-Q(1,4))**2)
    assert X**3>U and C==Q(512,1815) and C*U<1-Q(9,10)**2
    assert 1+Q(5,4)*C/Q('1.9')<Q(6,5)
    assert 4*U<=Q('.45') and 4*U**2<=Q('.1') and Q(6,5)*U<Q('.32')
    assert down(X)-Q(6,5)*up(U)>Q('.22')*up(Q(6,5))
    exact(((x*sp.sqrt(x*(1-x))-v)**2-x*(1-x-v)).expand()-(-x*(1+x)*(1-x)**2+v*x*(1-2*sp.sqrt(x*(1-x)))+v**2))
    assert Q('.68')-Q('.5')-Q('.32')/4>0
    for a0 in (Q('.22'),Q('.63')):assert 4*a0*a0*(Q('.455')-a0*a0)>Q('.225')**2
    # Anchor symmetric and alternative bounds: compare exact formal slacks.
    exact(p*(al+d)-(t+al/2)**2-al*(p-t-al/4)-p*d+t**2)
    exact(p*b**2/4-b*q+q*q/p-p*(b-2*q/p)**2/4)
    exact((sp.sqrt(G*al)-sp.sqrt(d*j/G))**2+(sp.sqrt(G*p)/2-P*sp.sqrt(d/G))**2+P*sp.sqrt(p*d)+2*sp.sqrt(al*d*j)-G*al-d*(P**2+j)/G-G*p/4)
    exact(1-b-c+r+s-(b*r+c*s)/G-((b/G-1)*(b-r)+(c/G-1)*(c-s)+1-(b*b+c*c)/G))
    exact((b*b/(4*(1-b))-b/4)*p+al*(1-r-b)+d*(1-2*b)-(2*b-1)*(b*p/(4*(1-b))-al-d)-al*(b-r))
    exact(1-R-f*f/(1+R)-(1-R*R-f*f)/(1+R))
    exact((b*r+c*s-r**2-s**2).subs(s,f*P)/f-(b-r)*r/f-P*(c-f*P))
    assert Q(4,5)/4==Q(1,5)
    return ['A_B_seam','E_coordinates_and_caps','Bsmall_Blarge','S_z','small_u','concavity','Young_losses','Jf_identity']

def complex_checks():
    import sympy as sp
    I=sp.I
    def check(X):assert X.applyfunc(sp.expand).applyfunc(sp.simplify).is_zero_matrix
    # Complex star compression with both local marginals non-real and unequal dimensions.
    m,n=2,3;D=m*n;psi=sp.Matrix([1+I,2-I,0,2*I,-1+I,1]);psi/=sp.sqrt((psi.H*psi)[0])
    V=psi.reshape(m,n);A=V*V.H;B=V.T*V.conjugate()
    assert A!=A.T and B!=B.T
    T=(sp.kronecker_product(psi,sp.eye(D))-sp.kronecker_product(sp.eye(D),psi))/sp.sqrt(2)
    rows=[(j*n+a)*D+i*n+b for i in range(m) for a in range(n) for j in range(m) for b in range(n)]
    check(T.H*T-sp.eye(D)+psi*psi.H)
    check(T.H*T[rows,:]-sp.kronecker_product(A,sp.eye(n))+sp.kronecker_product(sp.eye(m),B))
    # Rectangular complex split: choose TBT=M A2 M*, with noncommuting T,B and singular A2.
    B=sp.Matrix([[4,I],[-I,2]]);T=sp.Matrix([[2,1+I],[1-I,3]]);M=sp.Matrix([[1,I,1],[I,2,0]])
    assert B.is_positive_definite and T.is_positive_definite and T*B!=B*T
    J=M.H*(M*M.H).inv();A2=(J*T*B*T*J.H).applyfunc(sp.expand);check(M*A2*M.H-T*B*T)
    assert A2.rank()==2 and A2.is_positive_semidefinite
    for val,_,vectors in T.eigenvects():
        w=vectors[0];check(w.H*M*A2*M.H*w-val**2*(w.H*B*w))
    # Full product decomposition I-|psi><psi|, including zero Schmidt amplitudes,
    # followed by a genuinely complex rectangular change of local frames.
    def unitary(a):
        w=sp.Matrix(a);return (sp.eye(len(a))-2*w*w.H/sp.expand((w.H*w)[0])).applyfunc(sp.expand)
    U=unitary([1+I,-2*I,1]);V=unitary([1,2-I,2*I,3]);K=sp.kronecker_product(U,V).applyfunc(sp.expand)
    C=sp.Matrix([[1+I,2,3-I,I],[1,-I,2*I,1-I],[2,-1,3*I,1]])
    c=C.reshape(12,1);PT=sp.Matrix(12,12,lambda i,j:c[4*(i//4)+j%4]*sp.conjugate(c[4*(j//4)+i%4]))
    for r in [[sp.Rational(6,7),sp.Rational(3,7),sp.Rational(2,7)],[sp.Rational(3,5),sp.Rational(4,5),sp.Integer(0)]]:
        w=sp.zeros(12,1);S=sp.zeros(12)
        for i in range(3):w[5*i]=r[i]
        for i in range(3):
            for j in range(i+1,3):
                for a in [1,I,-1,-I]:
                    x=sp.zeros(3,1);y=sp.zeros(4,1)
                    x[i]=y[i]=sp.sqrt(r[j]);x[j]=a*sp.sqrt(r[i]);y[j]=-sp.conjugate(a)*sp.sqrt(r[i])
                    v=sp.kronecker_product(x,y);S=(S+v*v.H/4).as_mutable()
                    if a==I:
                        z=(K*v).applyfunc(sp.expand);u=sp.expand(((U*x).H*C*(V*y))[0])
                        check(z.H*PT*z-sp.Matrix([[u*sp.conjugate(u)]]))
        for i in range(3):
            for j in range(4):
                if i!=j:S[4*i+j,4*i+j]+=1-(r[i]*r[j] if j<3 else 0)
        check(S-sp.eye(12)+w*w.H);check(K*S*K.H-sp.eye(12)+(K*w)*(K*w).H)
    # Noncommuting Gram blocks and exchange inequalities.
    L=sp.Matrix([[1,I],[I,2-I],[3*I,1],[2-I,-I],[3,1],[2*I,3-I],[1,1+I]])
    L[:,1]=L[:,1]-L[:,0]*(L[:,0].H*L[:,1])[0]/(L[:,0].H*L[:,0])[0]
    L=L.applyfunc(sp.expand);Y=L*L.H;U=L[:2,:].H*L[:2,:];V=L[2:4,:].H*L[2:4,:]
    assert U*V!=V*U
    sign=sp.diag(1,1,-1,-1);Y0=Y[:4,:4];X=Y0-sign*Y0*sign
    check(X[:2,2:]-2*Y0[:2,2:]);check(Y0-X-(sign*L[:4,:])*(sign*L[:4,:]).H)
    assert sp.expand(sp.trace((U+V)**2-(U-V)**2-X[:2,2:]*X[:2,2:].H))==0
    assert sp.expand(sp.trace(Y[:4,4:]*Y[:4,4:].H-(L[:4,:]*(L.H*L-U-V)*L[:4,:].H)))==0
    return ['wedge_star_complex_2x3','split_rectangular_singular_A2','PT_integral_complex_3x4_full_and_zero_Schmidt','weighted_Gram_noncommuting']

if __name__=='__main__':
    result=dict(replay=replay(),cover=independent(),algebra=algebra_and_seams(),complex=complex_checks())
    print(json.dumps(result,separators=(',',':')))
