"""Exact coefficients from the logarithmic derivative, with an independent finite Euler multiplication."""
from math import comb, cos, exp, log, pi, sqrt
import hashlib,json
def coefficients(f,nmax):
    sigma=[0]*(nmax+1)
    for j in range(1,nmax+1):
        for k in range(j,nmax+1,j):sigma[k]+=j*f(j)
    c=[1]
    for n in range(1,nmax+1):
        q,r=divmod(-sum(sigma[j]*c[n-j] for j in range(1,n+1)),n)
        assert r==0
        c.append(q)
    return c
def direct(f,nmax):
    c=[1]+[0]*nmax
    for k in range(1,nmax+1):
        for n in range(nmax,0,-1):
            c[n]+=sum((-1)**j*comb(f(k),j)*c[n-j*k] for j in range(1,min(n//k,f(k))+1))
    return c
def runs(c):
    starts=[i for i in range(1,len(c)) if (c[i]>=0)!=(c[i-1]>=0)]
    return [b-a for a,b in zip([0]+starts,starts)]
def main():
    zeta3=1.2020569031595942854
    k=3*sqrt(3)/4*(2*zeta3)**(1/3)
    C=1.5*(pi/k)**1.5
    report={'finite_bound':4200,'specific':{},'quasipolynomial':{}}
    for tag, f in [('specific',lambda j:j),('quasipolynomial',lambda j:j if j%5 else j//5)]:
        a=coefficients(f,4200)
        assert direct(f,100)==a[:101]
        report[tag]['hash']=hashlib.sha256((' '.join(map(str,a))).encode()).hexdigest()
        if tag=='specific':
            r=runs(a)
            assert r[:15]==[1,3,5,7,7,8,8,10,10,11,11,12,13,13,13]
            report[tag].update(complete_runs=len(r),run_growth_constant=C,last_runs=r[-10:])
            control=[]
            for n in (500,1000,2000,4000):
                s=(2*zeta3/n)**(1/3)
                logamp=log(2)+0.16542114370045093+5/12*log(s)-0.5*log(6*pi*n)+.75*n*s
                v=(1 if a[n]>=0 else -1)*exp(log(abs(a[n]))-logamp)
                control.append((n,v,cos(k*n**(2/3)+5*pi/36)))
            report[tag]['normalized_values_and_cosine']=control
        else:
            err=[n for n,v in enumerate(a) if v==0 or ((v>0)!=(n%5==0))]
            assert err==[4,6,19]
            report[tag]['finite_exceptions']=err
    print(json.dumps(report,indent=2))
if __name__=='__main__':main()
