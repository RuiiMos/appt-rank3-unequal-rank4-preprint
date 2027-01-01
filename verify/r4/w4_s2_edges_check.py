"""Integer/rational certificate: cone audit and unequal rank-three APPT edges."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys, json, hashlib, subprocess
if not __debug__: raise RuntimeError('assertions required')
N=10**8

def up(a,b):return (a+b-1)//b
def ceil_sqrt(a):return isqrt(a-1)+1 if a else 0

def column_one(step=200):
    # x, v=(x+z-1)/delta, w=(y-mu)/delta and delta. Directed bounds, no floats.
    H=N//step;tot=0;act=0;pk=F(0);ratio=F(0);gap=N;zeta=F(100)
    for x in range(N//2,N,H):
        X=x+H;A=ceil_sqrt(x*(N-x));a=isqrt(X*(N-X));C=x*x+(N-x)**2
        B=2*A;M=2*(X+2*A-N)
        for v in range(0,N//2,H):
            V=v+H;w=(N*N-M*V)//B
            assert w>0
            for d in range(0,N//2,H):
                tot+=1;D=d+H
                # w improves via normalized HS and tangency inequalities.
                lo=w;hi=2*N;stop=False
                for _ in range(3):
                    f=N//2+v+d*(v*v+lo*lo)//(2*N*N)
                    if f>=N:stop=True;break
                    hi=ceil_sqrt(up((N*N-f*f)*N*N,C))
                    lo=max(lo,((N*N-M*V)*N+d*(v*v+(v+lo)**2))//(B*N))
                    if hi<=lo:stop=True;break
                if stop:break
                S=(M*V+B*hi-N*N)*N-d*(v*v+(v+lo)**2)
                if S<=0:break
                T=ceil_sqrt(up(D*S,N*N));y=a-up(D*V,N);m=a-up(D*(V+hi),N);z=N-X+v*d//N
                g=z*y-X*T;h=z*m-X*T;P=g*h
                assert z>T and m>T and h>0,(x,v,d,z,m,T,h)
                f=N//2+v+d*(v*v+lo*lo)//(2*N*N);L=N**4-C*lo**2-N*N*f*f
                if L<=0:break
                act+=1
                # ell<=D^2 L/(N^2 P), ell/delta<=D L/(N P).
                q=D*D*L;r=N*N*P
                margin=2*(v+lo)*r-X*(N//2+T)*D*L
                assert 25*q<6*r and margin>0 and margin**2>5*q*r*N*N,(x,v,d,D,T,z,y,m,lo,hi,F(q,r),F(margin,N*r))
                if q*pk.denominator>r*pk.numerator:pk=F(q,r)
                if D*L*ratio.denominator>N*P*ratio.numerator:ratio=F(D*L,N*P)
                gap=min(gap,h//N)
                if margin*zeta.denominator<N*r*zeta.numerator:zeta=F(margin,N*r)
    return dict(step=step,visited=tot,active=act,leak_upper=str(pk),relative_upper=str(ratio),gap_lower=str(F(gap,N)),Z_lower=str(zeta))


def negative_Q():
    tot=act=corner=0;pl=F(0);rel=F(0);minZ=F(9);mingap=N;depth=0
    def visit(z,Z,v,V,d,D,lvl):
        nonlocal tot,act,corner,pl,rel,minZ,mingap,depth
        tot+=1;depth=max(lvl,depth)
        x=max(N//2,N-Z-up(D*V,N));X=N-z-v*d//N
        if X<x:return
        a=isqrt(z*(N-z));A=ceil_sqrt(Z*(N-Z));B=2*A;M=2*(N-z-2*a);mv=max(M*v,M*V)
        if a+v*d//N>X:return
        C=x*x+z*z;lo=max(0,(N*N-mv)//B);hi=ceil_sqrt(up(N**4,C))
        for _ in range(5):
            if lo>=hi:return
            H=2*v*v+max(0,v-hi,lo-V)**2
            S=(B*hi+mv-N*N)*N-d*H
            if S<=0:return
            T=ceil_sqrt(up(D*S,N*N))
            # f=gap2/delta=.5-v+.5delta*(v^2+w^2)+T^2/(2delta)
            flo=N//2-V+d*(v*v+lo*lo)//(2*N*N)
            fhi=N//2-v+up(D*(V*V+hi*hi)+S,2*N*N)
            f=max(0,flo,-fhi)
            if f>=N:return
            hi=min(hi,ceil_sqrt(up((N*N-f*f)*N*N,C)))
            lo=max(lo,((N*N-mv)*N+d*H)//(B*N))
        if lo>=hi:return
        L=N**4-C*lo**2-N*N*f*f
        if L<=0:return
        y=a+v*d//N;m=a+min((v-hi)*d,(v-hi)*D)//N
        g=z*y-X*T;h=z*m-X*T;P=g*h
        q=D*D*L;r=N*N*P;loss=X*(min(X,N//2+up(V*D,N))+T)
        margin=2*(lo-V)*r-loss*D*L
        if h>0 and z>T and m>T and 25*q<6*r and margin>0 and margin**2>5*q*r*N*N:
            act+=1
            if q*pl.denominator>r*pl.numerator:pl=F(q,r)
            if D*L*rel.denominator>N*P*rel.numerator:rel=F(D*L,N*P)
            if margin*minZ.denominator<N*r*minZ.numerator:minZ=F(margin,N*r)
            mingap=min(mingap,h//N);return
        if Z<=16*N//100 and D<=N//1000 and min(v,lo)>=94*N//100 and max(V,hi)<=106*N//100 and h>0 and P*1000>=N**4 and T<min(z,m):
            corner+=1;return # analytic corner
        assert lvl<54,(z,Z,v,V,d,D,T,lo,hi,g,h,L,q/r if r else 0)
        if 8*(Z-z)>=max(4*(D-d),V-v):
            l=(z+Z)//2;visit(z,l,v,V,d,D,lvl+1);visit(l,Z,v,V,d,D,lvl+1)
        elif 4*(D-d)>=V-v:
            l=(d+D)//2;visit(z,Z,v,V,d,l,lvl+1);visit(z,Z,v,V,l,D,lvl+1)
        else:
            l=(v+V)//2;visit(z,Z,v,l,d,D,lvl+1);visit(z,Z,l,V,d,D,lvl+1)
    visit(14644660*N//100000000,N//2,0,3*N,0,N//2,0)
    return dict(visited=tot,active=act,corner=corner,depth=depth,leak_upper=str(pl),relative_upper=str(rel),gap_lower=str(F(mingap,N)),Z_lower=str(minZ))


def multi():
    # Exact multipliers for |adverse columns| > 1, all nonnegative.
    approximants=[(99,0,14),(98,20,0),(98,17,9),(98,2,20),(93,20,30),(91,41,0),(91,37,20),(86,32,39),(82,54,0),(83,49,27),(70,48,52),(66,66,35),(65,66,50),(65,70,28),(71,71,0),(70,70,16),(66,65,38),(70,70,9)]
    def coeff(t):
        r=ceil_sqrt(sum(u*u for u in t)*10**8);return [F(10**4*u,r) for u in t]
    def test(w,p,t):
        a,b,c=coeff(t);assert a*a+b*b+c*c<=1
        u,v,r=w;A=1-u*u;B=1-v*v;C=1-r*r;D=a/2-u*v;E=b/2-u*r;G=c/2-v*r
        if p==0:A-=(a*a+c*c)/4;B-=b*b/4;D-=a*b/4
        if p==1:A-=(a*a+b*b)/4;B-=c*c/4;D-=a*c/4
        if p==2:A-=(a*a+b*b+c*c)/4
        return A>0 and A*B>D*D and A*B*C+2*D*E*G>A*G*G+B*E*E+C*D*D
    checks=0;used={}
    def run(edge,l,h):
        nonlocal checks
        w=[2/(2+l),2/(2+l),1-1/(h*h+2*h)] if edge==1 else [1-l*l/(1+2*l),2*h/(1+2*h),2*h/(1+2*h)]
        for p in range(3):
            q=next((t for t in approximants if test(w,p,t)),None)
            if q is None:
                assert h-l>F(1,100000),(edge,l,h,p)
                run(edge,l,(l+h)/2);run(edge,(l+h)/2,h);return
            used[str(q)]=used.get(str(q),0)+1;checks+=1
    for i,l in [(1,F('.47')),(2,F('.605'))]:run(i,l,F(1))
    return dict(checks=checks,multipliers=used)

def edge1_tip():
    # k in [sqrt(2)-1,.47]; the largest off-minimum negative magnitude is n.
    # certify via LDL all three branches with a small rational data set.
    def pd(l,h,branch):
        a=2/(2+l);c=1-1/(h*h+2*h);f=[a,a,c,0,0]
        M=[[int(i==j)-u*v for j,v in enumerate(f)] for i,u in enumerate(f)]
        x,y,z,m,n=range(5)
        def add(i,j,a):
            a=F(a)/2;M[i][j]+=a;M[j][i]+=a
        if branch<2:
            add(x,y,1);add(x,m,-1)
            # term s*(.121*(x+y)-z)*(x+y) <= 0
            b=F('.8') if branch==0 else F('.17')
            for u in [x,y]:
                for v in [x,y]:add(u,v,F('.121')*b)
                add(u,z,-b)
            if branch==0: # m*n>=x*z
                add(x,z,'.8');add(m,n,'-.8')
            else: # x*n>=y*m
                add(y,m,'.3');add(x,n,'-.3')
        else: # x*n<y*m; second largest positive product = x*z
            A,B,C=[(93,-35,12),(94,-33,13),(95,-30,14),(96,-22,16),(97,-14,18)][branch-2]
            r=ceil_sqrt(10**8*(A*A+B*B+C*C));A,B,C=[F(10000*u,r) for u in (A,B,C)];assert A*A+B*B+C*C<=1
            add(x,y,A);add(x,m,-A);add(x,z,B);add(y,m,-B);add(y,z,C);add(x,n,-C)
        for i in range(5):
            if M[i][i]<=0:return False
            for j in range(i+1,5):
                for k in range(i+1,5):M[j][k]-=M[j][i]*M[i][k]/M[i][i]
        return True
    def run(l,h):
        if pd(l,h,0) and pd(l,h,1) and any(pd(l,h,b) for b in range(2,7)):return 1
        assert h-l>F(1,10**6),(l,h)
        return run(l,(l+h)/2)+run((l+h)/2,h)
    return run(F('.4142'),F('.47'))

def edge2_tip(residual=False):
    # Use first two and fifth/sixth product discrepancies in the x*nu branch.
    def check(l,h,case):
        u=1-l*l/(1+2*l);s=2*h/(1+2*h);f=[u,s,s,0,0,0]
        M=[[int(i==j)-a*b for j,b in enumerate(f)] for i,a in enumerate(f)]
        x,y,z,m,n,T=range(6)
        def add(i,j,a):
            a=F(a)/2;M[i][j]+=a;M[j][i]+=a
        if residual:
            lam=F('.4')
            add(x,x,lam)
            for k in range(3):add(x,k,-lam*F('.835')*f[k])
        if case==0:
            a,b,c=63,76,18
            r=ceil_sqrt((a*a+b*b+c*c)*10**10);a,b,c=[F(100000*i,r) for i in (a,b,c)]
            assert a*a+b*b+c*c<=1
            add(x,y,a);add(x,m,-a);add(x,z,b);add(y,m,-b);add(y,z,c);add(x,n,-c)
        else:
            group=(case-1)//3;mode=(case-1)%3
            a,b,c=[(64,68,25),(63,71,23),(66,70,19),(72,61,25),(71,64,22),(72,64,19)][case-1]
            r=ceil_sqrt((a*a+b*b+2*c*c)*10**10);a,b,c=[F(100000*i,r) for i in (a,b,c)]
            assert a*a+b*b+2*c*c<=1
            add(x,y,a);add(x,m,-a);add(x,z,b);add(x,n,-b);add(z,n,c)
            if not group:add(y,n,c)
            else:add(z,m,c)
            if mode==2:add(x,T,-F('1.414214')*c)
            else:add(x,T,-c);add([y,m][mode],T,-c)
        for i in range(6):
            if M[i][i]<=0:return False
            for j in range(i+1,6):
                for k in range(i+1,6):M[j][k]-=M[j][i]*M[i][k]/M[i][i]
        return True
    def run(l,h,case):
        if check(l,h,case):return 1
        assert h-l>F(1,10**6),(l,h,case)
        return run(l,(l+h)/2,case)+run((l+h)/2,h,case)
    if residual:return [run(F('.5'),F('.57'),i) for i in range(1,7)]
    return [run(F('.5') if i==0 else F('.57'),F('.605'),i) for i in range(7)]

def elementary_checks():
    import sympy as sp
    x,y,z,k,j,h,t,T,d,m,u,q,w,v,a,l=sp.symbols('x y z k j h t T d m u q w v a l')
    V=(1-k*k*q)*x+2*k*q*y+(1-q)*z-1
    de=1-x*x-y*y-z*z-m*m-T*T;Q=x+z-1;J=y-m;M=2*x/q-2;L=Q+J
    zero=lambda r: sp.cancel(r)==0
    assert zero(de-(M*L+(2*y-M)*J-2*(k*x-y)**2-Q**2-J**2-T**2-2*x*V/q))
    assert zero(2*y-M.subs(q,1/(k*k+2*k))-(2-2*y-2*y*y/x-4*(1+y/x)*(k*x-y)-2*(k*x-y)**2/x))
    assert zero(M.subs(q,1/(1+2*k))-2*y-(2*x-2+2*y+4*(k*x-y)))
    assert zero(-4*(1+y/x)*h*j-2*h**2-j**2-(2*(1+y/x)**2-1)*j**2+2*(h+(1+y/x)*j)**2)
    assert zero(4*h*t-2*h**2-t**2-t**2+2*(h-t)**2)
    assert zero(sp.diff((2-2*m)/x+(7*d-2*m*m)/x**2,x)-(4*m*m-14*d-(2-2*m)*x)/x**3)
    assert zero(x*z-y*m-(de/2+Q+(Q**2+J**2+T**2)/2))
    assert zero(x*y+x*z+y*z-(x+y+z)*m-(de/2+L+L**2/2+T**2/2))
    pos=de.subs({z:1-x+q,y:u-q,m:u-q-j})
    neg=de.subs({x:1-z-q,y:u+q,m:u+q-j})
    assert zero(pos-(2*(x*(1-x)-u**2)+2*(x+2*u-1)*q+2*u*j-2*q*q-(q+j)**2-T*T))
    assert zero(neg-(2*(z*(1-z)-u**2)+2*(1-z-2*u)*q+2*u*j-2*q*q-(q-j)**2-T*T))
    # C6 elementary constants and six rank-one downdates verified by rational LDL.
    for ray in [(1,1,1),(7,6,6),(6,6,5)]:
        a0,b0,c0=ray;assert sum(ray)**2>4*(a0*a0+b0*b0) and a0*a0<2*b0*c0
        for part in [(2,1),(1,1,1)]:
            g=F('1.733');B=[[g*int(i==j)+F(int(i!=j),2)-sum(max(i,j)<p for p in part)/(4*g)-4*g*ray[i]*ray[j]/sum(ray)**2 for j in range(3)] for i in range(3)]
            for i in range(3):
                assert B[i][i]>0
                for j in range(i+1,3):
                    for k in range(i+1,3):B[j][k]-=B[j][i]*B[i][k]/B[i][i]
    assert F('1.733')**2>3 and F('.817')**2>F(2,3) and F('.409')**2>F(1,6)
    assert F('.245')*(1+F('1.014'))<F('.5') and F('1.014')**2>=F(37,36)
    assert F('.817')**2*18/(4*17*F('.245'))<F('.722')
    assert F('.0817')>F('.49')/6 and F('.817')*3/17<F('.1442') and F('.245')/34>F('.0072')
    a0=F('.135');b0=F('1.6')*F('.1442');c0=F('.71');n0=F('.35')
    assert F('.865')**2<F(3,4) and 12*F('.29')**2>1 and 3*F('.6')**2>1
    assert c0*n0*n0>b0*n0+a0*a0/4 and 2*c0*n0>b0
    assert b0*b0/(4*c0)+a0*a0/4<F('.16')**2 and b0*b0/(4*c0)+F('.24')*(a0-F('.24'))<0
    assert F('.5')-n0*(F('.817')+F('.1442')/3)>F('.197')
    assert F(5,6)**2+F(5,3)>2
    assert F('4.8')<5-F(5,4)/10-F(1,1600)
    # The singular rank-two endpoint of Edge1.
    assert F('1.414214')**2>2>F('1.4142')**2
    assert F('.14644660')==F('.5')-F('1.4142136')/4 and F('1.4142136')**2>2
    assert F('.121')*(1+F('1.414214'))/2<F('.1464466')
    assert F('.1464466')*F('.8535534')>F('.35355')**2 and 2*(F('.8535534')-2*F('.35355'))<F('.3')
    assert F('.16')*F('.84')<F('.367')**2 and F('.68')/F('.367')>F('1.8')
    assert F('2.5')*F('.734')-F('1.5')<F('.34')
    assert F('4.5')*F('.94')**2-F('1.708')*F('1.06')**3-F('.5')*F('1.06')**2>1
    assert F('9.5')*F('.94')>F('1.42')*F('1.06')**2
    assert F('1.66')**2>1700*F('.001')*F('.34')
    assert F('1.414214')**2>2 and F('.121')*F('1.208')<F('.1464466')
    # A strict scalar countermodel to closing Edge2 by the reverse sorted-product norm alone.
    r=[16000,4001,4001,999,999,0,0,-4000,-4000];assert sum(r)==18000
    delta=18000**2-sum(a*a for a in r);p=sorted(a*b for i,a in enumerate(r) for b in r[:i]);assert delta>0
    ratio=F(sum((a+b)**2 for a,b in zip(p,p[::-1])),delta**2)
    assert ratio<1 and 7*r[0]+4*(r[1]+r[2])>8*18000
    return dict(PD=6,completion='PASS',corners='PASS',pseudo_ratio=str(ratio))


def replay():
    root=Path(__file__).resolve().parent.parent/'r3';audit=json.loads((root/'chief_unequal_r3_audit.json').read_text())
    f=root/'chief_unequal_r3_redteam.py';assert hashlib.sha256(f.read_bytes()).hexdigest()==audit['script_sha256']
    answer=json.loads(subprocess.check_output([sys.executable,'-B',str(f)]))
    assert answer==audit['checks']
    return answer


def c6_independent(chief):
    def cap(r):return F(361,500)*r*r if 10*r<=1 else (721*r-36)/5000
    # recompute with slightly outward coarser sqrt grid 1/10^6
    count=0;ma=F(1)
    for i in range(350):
        n=F(i,1000);v=F(i+1,1000);t=cap(v);D=F(6,25);raw=0
        for _ in range(5):
            raw=(2+D)*t-n*n
            if raw<0:break
            D=min(D,t+raw/3)
        if raw<0:continue
        count+=1;d=4*raw/3;T=F(ceil_sqrt(up(2*raw.numerator*10**12,3*raw.denominator)),10**6)
        mu=F(1,2)-D;f=F(1,2)-t/3;w=F(1,2)+F(817,1000)*v;z=f-F(817,1000)*v
        assert f>F(1634,1000)*v and min(mu,z)>T and 0<mu<=F(1,2)
        assert 2*mu**2>7*d+(1-mu)*w
        alpha=max((2*w-1)/w+4*d,(2*w*(1-mu)+7*d-2*mu**2)/w**2,28*d)
        assert alpha<1
        L=(1-alpha)/(6*w-2);C=min((f-F(409,1000)*v)**2,mu*z)-w*T
        P=(F(1,2)+F(409,1000)*v)**2+w*T
        assert C>0 and 25*d*d<6*C*C
        U=2*C*C*L-P*d;assert U>0 and U*U>5*d*d*C*C
        ma=min(ma,(U*U-5*d*d*C*C)/C**4)
    assert count==chief['C6_small']['active']==231
    # N=375e6 here, 1/8 of chief's scale. All integral computations.
    scale=375000000;unit=scale**2;h=scale//500;total=na=0;pk=F(0);slack=F(100)
    for b in range(175):
        v=(b+1)*h;n=b*h;t=cap(F(v,scale))*scale;assert t.denominator==1 and t.numerator%3==0
        f=scale//2-t.numerator//3;z=f-817*v//1000;w=scale//2+817*v//1000
        assert 817*v%1000==409*v%1000==0 and v%2==0 and n%2==0
        p=(f-409*v//1000)**2;U=(scale//2+409*v//1000)**2
        for i in range(130,250):
            m=i*h;g=m*z;lo=max(0,3*f*(f-m-h)-v*v//2);hi=(3*scale*(scale-2*m)-2*n*n)//4
            for j in range(80):
                total+=1;d=unit-3*f*f-m*m-n*n-(j*h)**2
                if min(hi,d)<=0 or lo*lo>3*d*d:continue
                na+=1;Y=w*((j+1)*h)
                assert lo<=hi and f>=2*(817*v//1000) and min(z,m)>(j+1)*h
                # use denominator 225 for ratios after multiplying the costs by 225/2
                assert 15*(p-Y)>4*lo and g>Y
                C=min(225*(p-Y)**2-120*lo*p,225*(g-Y)**2+120*lo*g)+8*lo**2
                B=225*d*d-72*lo*lo
                assert C>0 and 0<=25*B<6*C
                residual=max(d,4*lo-2*d)*C-2*(U+Y)*B
                den=(2*d*C)**2;num=residual**2-20*B*d*d*C
                assert residual>0 and num>0
                if num*slack.denominator<den*slack.numerator:slack=F(num,den)
                if B*pk.denominator>C*pk.numerator:pk=F(B,C)
    assert (total,na)==(1680000,332366) and pk==F(chief['C6_large']['max_ell_bound'])
    assert (slack*10**6).__floor__()==chief['C6_large']['squared_slack_floor_1e6']
    return dict(small=[350,count,int(ma*10**6)],large=[total,na,int(slack*10**6)],ellmax=str(pk))

if __name__=='__main__':
    result={'algebra':elementary_checks(),'chief_C6':c6_independent(replay()),'one_column_Q_nonnegative':column_one(),
            'one_column_Q_negative':negative_Q(),'PD':multi(),'edge1_tip':edge1_tip(),
            'edge2_tip':edge2_tip(),'edge2_residual_x':edge2_tip(True),'result':'PASS'}
    print(json.dumps(result,separators=(',',':')))
