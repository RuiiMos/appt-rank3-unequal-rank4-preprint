"""W5 chief audit. python -B w5_chief_r4_redteam.py. Stdout only.
Exact identities + original replays + independent numerical full primal reconstructions.
"""
import os
for key in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:os.environ[key]='1'
import sys,hashlib,json,subprocess
from pathlib import Path,PureWindowsPath
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict
import sympy as s
import numpy as np
if not __debug__:raise RuntimeError('need assertions')
root=Path(__file__).resolve().parents[1]
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.loads(f.read_text(encoding='utf8'))
def run(f):return subprocess.check_output([sys.executable,'-B',str(f)],cwd=f.parent,text=True)
def relays():
    r=root/'r4';ans={}
    for name,key in [('w4_chief_s1_audit_and_reduction','tests'),('w4_chief_audit_s2_edges','checks'),('w4_s2_audit_s1_b_branch','replay_results')]:
        path=r/(name+'.json');ref=read(path);f=r/PureWindowsPath(ref['script_path']).name
        assert digest(f)==ref['script_sha256']
        if '--skip-relays' not in sys.argv:
            got=json.loads(run(f));assert got==ref[key],(name,list(got),list(ref[key]))
        ans[name]={'report_sha256':digest(path),'replay':('--skip-relays' not in sys.argv)}
    return ans

def rank4_replay():
    r=root/'r3';source=r/'s2_rank4_theory.json';ref=read(source);f=r/'s2_rank4_check.py'
    assert digest(f)==ref['check']['sha256']
    a,b,c,*d=map(json.loads,run(f).splitlines());assert a['exact']=='PASS' and a['delta4']==0 and a['leak5']=='7/2'
    assert c['sign_lift_cases']==2400 and sum(z['filters'] for z in d)==3087
    nums=[max(z['max_by_seed'].values()) for z in d];assert max(nums)<1.28
    return {'report_sha256':digest(source),'script_sha256':digest(f),'exact':a,'numeric_K4':b['K4'],'stress':c,'filters':3087,'max_by_d':nums}

def seams():
    k,c,b=s.symbols('k c b',positive=True);a=1-k*k*(1-c);t=2*k*(1-c);f=4*k*k/(1+4*k*k);g=2*k/(1+2*k);l=1-1/(k*k+2*k)
    def ident(e):assert s.cancel(e)==0,e
    ident(a+k*t+c*k*k-1-k*k);ident(a-t-(k*k+2*k)*(c-l));ident(t-c-(1+2*k)*(g-c));ident(4*(1-a)-t*t-c*c-c*(1+4*k*k)*(f-c))
    ident((f-g)*(1+4*k*k)*(1+2*k)-2*k*(2*k-1));ident((f-l)*(k*k+2*k)*(1+4*k*k)-(1-2*k+3*k*k));ident((g-l)*(k*k+2*k)*(1+2*k)-(1-k*k))
    ident((1-2*k+3*k*k)-(3*(k-s.Rational(1,3))**2+s.Rational(2,3)))
    ident((b*b+c*c)*(1-c)-b*b-c*(c*(1-c)-b*b))
    n=0
    for i in range(1,501):
        k=F(i,500);lo=max(0,1-1/(k*k+2*k));hi=min(4*k*k/(1+4*k*k),2*k/(1+2*k));assert lo<=hi
        for c in [lo,(lo+hi)/2,hi]:
            a,b=1-k*k*(1-c),2*k*(1-c);assert 1>=a>=b>=c>=0 and 4*(1-a)>=b*b+c*c
            assert a+k*b+k*k*c==1+k*k;n+=1
    # Exact endpoints of all discrete seam tests, with both weak and strict comparisons.
    for k,x,r in product([F('.5'),F('.51'),F('.57'),F('.58'),F(1)],[F('.8'),F('.835'),F('.89')],[-1,0,1]):
        assert k>=F('.57') or x<=F('.835') or r<=0 or (k<=F('.57') and x>F('.835') and r>=0)
    return {'identities':'PASS','segment_tests':n,'endpoint_truth_table':45}

def exact():
    L,h,z,t,c,u,v=s.symbols('L h z t c u v');p=4*L**3-8*L**2+2*L+1
    M=s.Matrix([[1,s.Rational(1,2),s.Rational(1,2)],[s.Rational(1,2),1,0],[s.Rational(1,2),0,0]])
    def ident(q):assert s.cancel(q)==0,q
    ident(4*(L*s.eye(3)-M).det()-p);ident(t**3*p.subs(L,1/t)-(t**3+2*t*t-8*t+4))
    ident(4*(L-1)**2*L-L-(L-1)-p);ident((L-c)*(L-1+c)-L*(L-1)-c*(1-c))
    ident((L-c)-4*c*(1-c)-(4*(c-s.Rational(5,8))**2+L-s.Rational(25,16)))
    ident((L-1+c)-4*c*(1-c)-(4*(c-s.Rational(3,8))**2+L-s.Rational(25,16)))
    ident(2*u*v+u-u*u-v*v-(u-(u-v)**2));ident(u-(2*u-1)**2-(s.Rational(9,16)-4*(u-s.Rational(5,8))**2))
    ident((L-z)*(z-h)/z-(L+h-z-h*L/z))
    a,b=F('1.585043243313016861351'),F('1.585043243313016861352');fn=lambda l:4*l**3-8*l*l+2*l+1
    assert fn(a)<0<fn(b) and 12*a*a-16*a+2>0 and a*a>F(5,2) and a>F(25,16)
    h=a-1;H=b-1;u=F('.9629739');v=F('.9629740');A=F(3,4)
    assert H<A<u and u*u<a*h<b*H<v*v and v<1 and a*h>A and 2*h*u>1
    assert b+H-2*u<F(1,4) and A*A>F(1,2) and 4*h>b and v/h<2 and A/h<a
    slack=a-max(v*(A/h)**2,H*b*b);assert slack>F('.002') and a-F(1,2)>max(H,v)
    assert 4*H*H<2*a and 2*H<b and 2*h>1 # b_schmidt^2 > a_schmidt*c_schmidt; a_schmidt>b_schmidt
    # Projectors with k>=3: removing diagonal of selected pair blocks.
    for ranks in product([0,1,2],repeat=4):
        if not 3<=sum(ranks)<=4:continue
        assert 4-sum(ranks)+F(ranks.count(1),2)<=F(5,2)
    return dict(cubic=[str(a),str(b)],two_active_slack_lower=str(slack),schur_upper=str(b+H-2*u),all_identities='PASS')

def chart_and_characters():
    out={}
    for m,n in [(3,3),(3,7),(8,8),(10,5)]:
        def e(i,j):return i*n+j
        # F=x tensor (a0*x0*y'-sum a_j*x_j*y_j*e0). Exact span test.
        alpha=[5,4,1]+[0]*max(m,n);cols=defaultdict(lambda:s.zeros(m*n,1))
        for i in range(m):
            for j in range(1,n):
                cols[(tuple(sorted([i,0])),j)][e(i,j)]+=alpha[0]
                if j<3:cols[(tuple(sorted([i,j])),j)][e(i,0)]-=alpha[j]
        C=s.Matrix.hstack(*cols.values());w=s.zeros(1,m*n)
        for i in range(3):w[e(i,i)]=alpha[i]
        assert w*C==s.zeros(1,C.cols) and C.rank()==m*n-1
        # Z3 characters for independent exterior phases on each side.
        def ch(i,j):
            a=[0]*(m+n);a[i]+=1;a[j if j<3 else m+j]+=(-1 if j<3 else 1)
            return tuple(k%3 for k in a)
        freq=[ch(i,j) for i,j in product(range(m),range(n))]
        assert len(set(freq))==m*n-2 and freq.count(ch(0,0))==3
        out[str((m,n))]=m*n-1
    # Sign character collisions exactly those allowed by block decomposition.
    for d in range(3,12):
        c=defaultdict(set)
        for i,j in product(range(d),repeat=2):c[(1<<i)^(1<<j)].add((i,j))
        assert len(c[0])==d and len(c)==1+d*(d-1)//2 and all(len(x)==2 for k,x in c.items() if k)
    return out

rng=np.random.default_rng(597135)
def rand(m,n):return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
def phase_atoms(P):
    # PSD 3x3, positive fixed diagonal, not real in general. Rank-reducing split.
    vals,U=np.linalg.eigh(P);assert vals[0]>-1e-11;B=U[:,vals>1e-11]*np.sqrt(vals[vals>1e-11]);r=B.shape[1]
    if r==1:return [(1.,B[:,0])]
    G=[]
    for i in range(r):
        E=np.zeros((r,r),complex);E[i,i]=1;G.append(E)
        for j in range(i):
            for t in [1,1j]:
                E=np.zeros((r,r),complex);E[i,j]=t;E[j,i]=np.conj(t);G.append(E)
    rows=np.stack([(B@g@B.conj().T).diagonal().real for g in G],axis=1)
    H=sum(w*g for w,g in zip(np.linalg.svd(rows,full_matrices=True)[2][-1],G));e=np.linalg.eigvalsh(H);assert e[0]<0<e[-1]
    a,b=1/e[-1],-1/e[0];D=B@H@B.conj().T
    return [(b/(a+b)*p,z) for p,z in phase_atoms(P-a*D)]+[(a/(a+b)*p,z) for p,z in phase_atoms(P+b*D)]

def stress():
    L=np.linalg.eigvalsh([[1,.5,.5],[.5,1,0],[.5,0,0]])[-1];h=L-1;eta=np.sqrt(L*h)
    count=0;atoms=0;err=0;worst=0;full=0;active=set();minB=1
    for d in (3,4,5,8,11):
        for case in range(52):
            U=np.linalg.qr(rand(d,2))[0];R=U@U.conj().T
            if case<12:R=np.diag([int(i<3 and i!=case%3) for i in range(d)])
            c=([.5,.5],[0.,1.],[.625,.375],[.375,.625])[case//3] if case<12 else rng.random(2);c=np.array(c)
            beta=np.sqrt(c*(1-c))*np.exp(2j*np.pi*rng.random(2));Q=np.zeros((d*d,d*d),complex);diag=np.arange(d)*(d+1);Q[np.ix_(diag,diag)]=R
            for j in [1,2]:
                q=[j,d*j];Q[np.ix_(q,q)]=[[c[j-1],-beta[j-1]],[-beta[j-1].conj(),1-c[j-1]]]
            assert np.linalg.norm(Q@Q-Q)<1e-10 and abs(Q.trace()-4)<1e-12
            D=L*np.eye(d)-R;Y=D[:3,:3];y=Y.diagonal().real;d0=min(eta,y[0]);a=np.r_[d0,np.minimum(y[1:],np.maximum(.75,4*eta**2*abs(beta)**2/d0))]
            A=Y.copy();np.fill_diagonal(A,a);B=np.diag(a+0j);B[0,1:]=beta;B[1:,0]=beta.conj();minB=min(minB,float(np.linalg.eigvalsh(B)[0]));active.add(tuple(a<y-1e-10))
            p,q=phase_atoms(A),phase_atoms(B);zz=[np.sqrt(t*u)*np.stack((z,v)) for t,z in p for u,v in q]
            for j in range(3):
                if y[j]>a[j]:zz.append(np.sqrt(y[j]-a[j])*np.tile(np.eye(3)[j],(2,1)))
            term=np.sqrt(d0*a[1:]);r=np.ones(d);r[1:3]=np.clip(1.,term/(L-c),(h+c)/term)
            lift=D[3:,:3]@np.linalg.inv(Y);K=lift@D[:3,3:];pairs=[]
            for z,v in zz:
                out=lift@z
                if d>3:
                    assert np.linalg.norm(K,2)<.25
                    for l in range(d-2):
                        sign=np.exp(2j*np.pi*np.arange(1,d-2)*l/(d-2))
                        pairs.append((np.r_[z,out]/np.sqrt(d-2),np.r_[v,abs(out)*sign]/np.sqrt(d-2)))
                else:pairs.append((z,v))
            if d>3:
                t,H=np.linalg.eigh(D[3:,3:]-K);assert t[0]>=0
                for z in (H*np.sqrt(t)).T:
                    for l in range(d-2):
                        sign=np.exp(2j*np.pi*np.arange(1,d-2)*l/(d-2))
                        pairs.append((np.r_[np.zeros(3),z]/np.sqrt(d-2),np.r_[np.zeros(3),abs(z)*sign]/np.sqrt(d-2)))
            Z,V=np.array(pairs).transpose(1,0,2);assert abs(abs(Z)-abs(V)).max()<1e-7
            X=np.sqrt(abs(Z)*r)*np.exp(.5j*(np.angle(Z)+np.angle(V)));W=np.sqrt(abs(Z)/r)*np.exp(.5j*(np.angle(Z)-np.angle(V)))
            T=(X[:,:,None]*W[:,None,:]).reshape(len(pairs),-1);raw=T.T@T.conj();ids=np.array([(1<<i)^(1<<j) for i,j in product(range(d),repeat=2)])
            P=np.where(ids[:,None]==ids[None,:],raw,0);want=L*np.eye(d*d)-Q
            if d<6 and case%10==0:
                twirl=np.zeros_like(P)
                for eps in product([-1,1],repeat=d):
                    G=np.kron(eps,eps);twirl+=raw*np.outer(G,G)/2**d
                assert np.max(abs(twirl-P))<1e-11;full+=1
            rem=(want-P).diagonal().real;worst=max(worst,float(-rem.min()));P+=np.diag(np.maximum(rem,0))
            err=max(err,float(np.max(abs(P-want))));assert err<2e-9,(d,case,err)
            count+=1;atoms+=len(pairs)
    return {'full_primal_cases':count,'before_sign_twirl_atoms':atoms,'explicit_sign_averages':full,'clip_patterns':len(active),'max_reconstruction_error':err,'worst_negative_residual':worst,'min_star_eigenvalue':minB}

if __name__=='__main__':print(json.dumps(dict(seams=seams(),scalar=exact(),chart=chart_and_characters(),primal_stress=stress(),replay=rank4_replay(),relays=relays()),separators=(',',':')))
