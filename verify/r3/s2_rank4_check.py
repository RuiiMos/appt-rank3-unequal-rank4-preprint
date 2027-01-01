"""Exact arithmetic checks + deterministic numeric stress tests. Writes no files."""
import os
for key in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:
    os.environ[key]='1'
from fractions import Fraction as F
from itertools import combinations
import json
import numpy as np
import sympy as s


def pt(W,d):
    if isinstance(W,s.MatrixBase):
        return s.Matrix(d*d,d*d,lambda i,j:W[i//d*d+j%d,j//d*d+i%d])
    return W.reshape(d,d,d,d).transpose(0,3,2,1).reshape(d*d,d*d)


def exact():
    l=F('1.585043243313016');u=F('1.585043243313017');h=l-1;k=u-1
    cubic=lambda z:4*z**3-8*z**2+2*z+1
    assert cubic(l)<0<cubic(u) and 12*l*l-16*l+2>0 and l>F(3,2)
    assert F('.630897613815144')*u<1<F('.630897613815146')*l
    # No use of rounded floats to decide scalar implications.
    eta0=F('.9629739');eta1=F('.9629740');alpha=F(3,4)
    assert eta0**2<l*h<u*k<eta1**2 and k<alpha<eta0<eta1<1
    assert l*l>F(5,2) and h>F(9,16) and l>F(25,16)
    assert alpha**2>F(1,2) and u+k-2*eta0<F(1,4)
    assert 2*h*eta0>1 and h*l>alpha and u/h<4
    assert eta1*(alpha/h)**2<l and k*u*u<l and k*u<1
    assert alpha/h<l and 4*(u+k-2*eta0)<l
    # At the most unbalanced rank-one direction, the star PSD test is tight.
    z=s.symbols('z'); poly=4*z**3-8*z**2+2*z+1
    assert s.expand(4*z*(z-1)**2-z-(z-1))==poly
    M=s.Matrix([[1,s.Rational(1,2),s.Rational(1,2)],[s.Rational(1,2),1,0],[s.Rational(1,2),0,0]])
    assert s.expand(4*M.charpoly(z).as_expr()-poly)==0
    a,b,c=s.symbols('a b c',real=True);v=s.zeros(9,1);v[0]=a;v[4]=b;v[8]=c
    W=pt(v*v.T,3);I=s.eye(9);Z=lambda i:I[:,i]
    Q=Z(0)*Z(0).T+Z(4)*Z(4).T
    for i,j in [(1,3),(2,6)]:
        q=Z(i)+Z(j);Q+=q*q.T/2
    assert Q*Q==Q and Q.trace()==4 and (Q*W).trace()==a*a+b*b+a*c+a*b
    assert s.expand((W**2).trace()-(a*a+b*b+c*c)**2)==0
    E=Q+(Z(1)-Z(3))*(Z(1)-Z(3)).T/2
    assert E**2==E and E.trace()==5
    # Exact [F,R] leakage at the APPT extremizer.
    U=s.kronecker_product(E,E);S=[9*(i%9)+i//9 for i in range(81)]
    R=[(j*3+a0)*9+(i*3+b0) for i in range(3) for a0 in range(3) for j in range(3) for b0 in range(3)]
    H=(U-U[:,S])/2
    assert H.trace()==10 and (H*H.extract(R,R)).trace()==s.Rational(13,2)
    # A nonrealizability test for the proposed scalar relaxation, NOT a BP spectrum claim.
    t=[591,451,345,203,70,26,-38,-199,-449];d=10**6-sum(x*x for x in t)
    assert sum(t)==1000 and d==38862 and sum(t[:4])==1590 and F(159,100)>u
    p=sorted(a*b for a,b in combinations(t,2));ratio=F(sum((a+b)**2 for a,b in zip(p,p[::-1])),d*d)
    assert ratio<F(1,20) and sum(t[:3])<1500
    # Horodecki 3x3, parameter 3/5, common denominator 5; full kernel projectors.
    A=3*s.eye(9);A[6,6]=A[8,8]=4;A[6,8]=A[8,6]=2
    for i,j in combinations([0,4,8],2):A[i,j]=A[j,i]=3
    T=pt(A,3);assert A.is_positive_semidefinite and T.is_positive_semidefinite
    def ker(B):
        C=s.Matrix.hstack(*B.nullspace());return C*(C.T*C).inv()*C.T
    G=ker(A)+pt(ker(T),3);eps=sum(G)/9
    assert G.trace()==5 and (G**2).trace()==s.Rational(460,63)
    assert eps<s.Rational(3,100) and 4*(G**2).trace()<s.Rational(6,5)**2*(5-9*eps)**2
    print(json.dumps(dict(exact='PASS',L=[str(l),str(u)],delta4=0,leak5='7/2',pseudo_reverse_ratio=str(ratio),horodecki_eps_cap=str(eps))))
    return np.array(G,dtype=float),float(eps)


rng=np.random.default_rng(217883)
def rand(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
def stress(L):
    # Check all inequalities needed for the rank-two diagonal and shared-pair branch.
    h=L-1;eta=np.sqrt(L*h);alpha=.75;ns=0;min_eig=1;max_q=0
    for d in range(3,9):
        for rep in range(400):
            V=np.linalg.qr(rand(d,2))[0];R=V@V.conj().T
            if rep<3:R=np.diag([int(i!=rep and i<3) for i in range(d)])
            D=L*np.eye(d)-R;Y=D[:3,:3];y=Y.diagonal().real
            t=rng.uniform(size=2) if rep>=3 else np.array([.5,.5]);b=t*(1-t)
            e=min(y[0],eta);f=np.minimum(y[1:],np.maximum(alpha,4*b*eta**2/e));diag=np.r_[e,f]
            R0=Y.copy();np.fill_diagonal(R0,diag)
            R1=np.diag(diag);R1[0,1:]=R1[1:,0]=np.sqrt(b)
            vals=min(np.linalg.eigvalsh(R0).min(),np.linalg.eigvalsh(R1).min());min_eig=min(vals,min_eig)
            assert vals>-1e-10 and np.max(diag-y)<1e-10
            t0=np.sqrt(e*f);r=np.r_[1,np.maximum(t0/(L-t),np.minimum(1,(h+t)/t0))]
            assert np.max(np.maximum(r,1/r))<2
            cost=np.sqrt(np.outer(diag,diag))*r[:,None]/r[None,:];cost[0,1:]+=t;cost[1:,0]+=1-t
            np.fill_diagonal(cost,0);max_q=max(max_q,cost.max());assert cost.max()<=L+1e-10
            if d>3:
                B=D[3:,:3];K=B@np.linalg.inv(Y)@B.conj().T
                assert np.linalg.eigvalsh(K).max()<.25 and np.linalg.eigvalsh(D[3:,3:]-K).min()>0
            ns+=1
    print(json.dumps(dict(sign_lift_cases=ns,min_PSD_eig=float(min_eig),max_off_cost=float(max_q))))


def seed_data(G,eps):
    f=np.eye(3);v=f.sum(axis=0);v/=np.linalg.norm(v)
    A=[np.kron(f[0],f[0]-f[1]),np.kron(f[2],f[1]-f[2]),np.kron(f[0]-f[1],f[2]),np.kron(f[1]-f[2],f[0]),np.kron(v,v)]
    P=sum(np.outer(z,z)/(z@z) for z in A);assert np.linalg.norm(P@P-P)<1e-13 and abs(P[4,4]-1/9)<1e-12
    # Shift caps may not give BP. Congruence quotients of the two interval endpoints
    # bound every BP intermediate shift if both endpoint traces are positive.
    seeds={'Tiles_base':P,'Tiles_eps_cap':P-np.eye(9)/9,'Horo_base':G,'Horo_eps_cap':G-eps*np.eye(9)}
    for t in [0,.2,.5,2.,5.]:
        den=1-t+t*t;a=(1-t)**2/den;b=t*t/den;c=1/den;W=np.zeros((9,9),complex)
        for i in range(3):
            for j,q in enumerate([a,b,c]):W[i*3+(i+j)%3,i*3+(i+j)%3]=q
            for j in range(3):
                if i!=j:W[4*i,4*j]=-1
        seeds['Choi' if t==0 else 'HaKye_'+str(t)]=W
    return seeds


def tests(G,eps):
    L,V=np.linalg.eigh([[1,.5,.5],[.5,1,0],[.5,0,0]]);L=float(L[-1]);v=abs(V[:,-1]);u=np.diag(v).reshape(-1);W=pt(np.outer(u,u),3)
    w=np.linalg.eigvalsh(W)[::-1];assert abs(w[:4].sum()-L)<1e-12
    print(json.dumps(dict(schmidt=v.tolist(),w=w.tolist(),K4=L)))
    stress(L)
    for d in range(3,9):
        seeds=seed_data(G,eps)
        for k in range(4,d+1,2):
            U=np.kron(np.eye(k//2),[[0,1],[-1,0]]);J=np.kron(np.eye(k),U);q=np.eye(k).ravel();B=np.eye(k*k)-np.outer(q,q)-J@pt(np.outer(q,q),k)@J.T
            seeds['BH_'+str(k)]=B;assert abs(np.linalg.eigvalsh(B)[-4:].sum()/B.trace()-8/(k*(k-2)))<1e-12
        scores={}
        for name,B in seeds.items():
            k=int(round(len(B)**.5));scores[name]=[]
            for trial in range(49):
                if trial==0:X=Y=np.eye(d,k)
                else:
                    X=rand(d,k);Y=rand(d,k)
                    if trial%2:
                        X*=np.exp(rng.uniform(-1,1,size=k));Y*=np.exp(rng.uniform(-1,1,size=k))
                C=np.kron(X,Y);T=C@B@C.conj().T;tr=T.trace().real;assert tr>0
                scores[name].append(float(np.linalg.eigvalsh(T)[-4:].sum()/tr))
            assert max(scores[name])<L
        print(json.dumps(dict(d=d,filters=len(seeds)*49,max_by_seed={a:round(max(b),9) for a,b in scores.items()})))


if __name__=='__main__':tests(*exact())
