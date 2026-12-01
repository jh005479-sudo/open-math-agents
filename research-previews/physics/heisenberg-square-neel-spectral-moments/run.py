"""Independent residual certificate for the four-by-four dynamic susceptibility."""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import spin as f


def propose(rhs, rows, energy):
    b = [v/f.SCALE for v in rhs]
    if not any(b):
        return [0]*len(b)
    diagonals = [(32-2*len(row))/4-float(energy) for row in rows]
    def mv(x):
        return [d*z-0.5*sum(x[j] for j in row) for d,z,row in zip(diagonals,x,rows)]
    r = b.copy()
    p = r.copy()
    x = [0.0] * len(b)
    rr = sum(z*z for z in r)
    begin=rr
    for _ in range(80):
        ap = mv(p)
        pp = sum(a*v for a,v in zip(ap,p))
        assert pp > 0
        alpha=rr/pp
        x = [v+alpha*z for v,z in zip(x,p)]
        r = [v-alpha*z for v,z in zip(r,ap)]
        new=sum(z*z for z in r)
        if new<1e-26*begin:
            break
        p = [v+(new/rr)*z for v,z in zip(r,p)]
        rr = new
    return [round(z*f.SCALE) for z in x]


def exact_resolvent(rhs, rows, energy, gap):
    x=propose(rhs,rows,energy)
    if not any(rhs):
        return Q(0),Q(0)
    den=4*energy.denominator
    ax=[energy.denominator*((32-2*len(row))*xi-2*sum(x[j] for j in row))-4*energy.numerator*xi for xi,row in zip(x,rows)]
    resid=[den*b-a for b,a in zip(rhs,ax)]
    lower=Q(sum(xi*(2*den*b-a) for xi,b,a in zip(x,rhs,ax)),den)
    upper=lower+Q(sum(r*r for r in resid), den**2)/gap
    return lower,upper


def su2_sus(states9,rows9,states8,weights,energy,eerr,rel,qx,qy):
    amplitude = dict(zip(states8, weights))
    total = [Q(0), Q(0)]
    for imaginary in (False,True):
        table=(0,1,0,-1) if imaginary else (1,0,-1,0)
        phase=[(-1)**(i%4+i//4)*table[(qx*(i%4)+qy*(i//4))%4] for i in range(16)]
        rhs=[sum(phase[i]*amplitude[t^(1<<i)] for i in range(16) if t>>i&1) for t in states9]
        lo, hi = exact_resolvent(rhs, rows9, energy, Q(1, 2))
        total[0] += lo
        total[1] += hi
    norm=32*sum(v*v for v in weights)
    extra=64*rel/(1-rel)+32*eerr
    return total[0]/norm-extra,total[1]/norm+extra


def outs(a,b,d=10):
    n = 10**d
    low = a.numerator*n//a.denominator
    hi = -((-b.numerator*n)//b.denominator)
    return f'[{low//n}.{low%n:0{d}d}, {hi//n}.{hi%n:0{d}d}]'


def interval_three(h, m1, m3, m5):
    # The numerator and the determinant intervals below are strictly positive.
    # All endpoints are Fractions; monotone operations suffice on this branch.
    d = h[0]*m3[0]-m1[1]**2, h[1]*m3[1]-m1[0]**2
    e = m1[0]*m5[0]-m3[1]**2, m1[1]*m5[1]-m3[0]**2
    t = h[0]*m5[0]-m1[1]*m3[1], h[1]*m5[1]-m1[0]*m3[0]
    assert min(d+e+t)>0
    p = f.integer_sqrt_bounds(e[0]/d[1])[0], f.integer_sqrt_bounds(e[1]/d[0])[1]
    s = f.integer_sqrt_bounds(t[0]/d[1]+2*p[0])[0], f.integer_sqrt_bounds(t[1]/d[0]+2*p[1])[1]
    return (m1[0]+h[0]*p[0])/s[1], (m1[1]+h[1]*p[1])/s[0]


def interval_two(h, m1, m3, max_y):
    # Upper-endpoint Gauss–Radau with the SU(2)-independent energy ceiling 8.
    dl,du=max_y*h-m1[1],max_y*h-m1[0]
    yl=(max_y*m1[0]-m3[1])/du
    yu=(max_y*m1[1]-m3[0])/dl
    assert 0<yl<=yu<max_y
    rl,ru=f.integer_sqrt_bounds(max_y)
    sl,su=f.integer_sqrt_bounds(yl)[0],f.integer_sqrt_bounds(yu)[1]
    # For two nodes with frequencies s,r and weights of total mass h,
    # the affine chord through (s²,s),(r²,r) gives (m1+h*s*r)/(s+r).
    return (m1[0]+h*sl*rl)/(su+ru), (m1[1]+h*su*ru)/(sl+rl)


def cell_upper(samples, partition):
    upper = Q(0)
    for group in partition:
        sums = [[Q(0), Q(0)] for _ in range(4)]
        for idx in group:
            multiplicity, cap_inputs = samples[idx]
            for total, (lo, hi) in zip(sums, cap_inputs):
                total[0] += multiplicity * lo
                total[1] += multiplicity * hi
        upper += interval_three(*sums)[1]
    return upper


def analytic_controls():
    # Two positive frequencies and rational masses saturate the dual exactly.
    for i in range(1,8):
        for j in range(i+1,9):
            x, y = Q(i,3), Q(j,2)
            u, v = Q(i+1,11), Q(j+1,13)
            moments = {k:u*x**k+v*y**k for k in (-1,0,1,3,5)}
            h = moments[-1]
            moment_boxes = {k:(moments[k],moments[k]) for k in (1,3,5)}
            assert f.upper(h,moment_boxes,x+y,x*y) == moments[0]
            bounds = interval_three((h,h),*(moment_boxes[k] for k in (1,3,5)))
            assert bounds[0] <= moments[0] <= bounds[1]
            d = h*moments[3]-moments[1]**2
            assert h*moments[1]-moments[0]**2 == d/(x+y)**2
    print('Exact two-frequency spectra and deficit identities checked.')


def main():
    analytic_controls()
    states, orbit, rows, reduced = f.lattice()
    vector, spectral_lo, spectral_hi, rel = f.perron(reduced)
    energy_lo, energy_hi = (96-spectral_hi)/4, (96-spectral_lo)/4
    midpoint = (energy_lo + energy_hi)/2
    energy = Q(midpoint.numerator*(1 << 115)//midpoint.denominator, 1 << 115)
    energy_error = max(abs(energy-energy_lo), abs(energy-energy_hi))
    weights = [vector[i] for i in orbit]

    excited, _, excited_rows, excited_reduced = f.lattice(9)
    trial = [1]*len(excited_reduced)
    for _ in range(96):
        trial = f.apply(excited_reduced, trial)
    trial_image = f.apply(excited_reduced, trial)
    excited_energy_lo = (96-max(Q(a,b) for a,b in zip(trial_image, trial)))/4
    assert excited_energy_lo-max(energy_hi,energy) > Q(1,2)
    print('Certified triplet-sector gap lower bound exceeds 1/2.')

    other_static = [Q(0), Q(0)]
    upper_sums = [Q(0)]*4
    samples = []
    grid = [(1,0,Q(1,2),4), (1,1,Q(0),4), (2,0,Q(0),2), (2,1,Q(-1,2),4)]
    for x, y, gamma, multiplicity in grid:
        infrared = 1/(8*(1+gamma))
        measured = f.moment_intervals(states, rows, weights, energy, energy_error, rel, x, y)
        mids = [sum(measured[k])/2 for k in (1,3,5)]
        inverse_lo, inverse_hi = su2_sus(excited, excited_rows, states, weights,
                                          energy, energy_error, rel, x, y)
        assert 0 < inverse_lo < inverse_hi < infrared
        assert inverse_hi - inverse_lo < Q(1, 10**18)

        cap = f.upper(infrared, measured, *f.cap_parameters(infrared, *mids))
        measured_cap = f.upper(inverse_hi, measured, *f.cap_parameters(inverse_hi, *mids))
        cauchy = f.integer_sqrt_bounds(infrared*measured[1][1])[1]
        two = interval_two(infrared, measured[1], measured[3], (8-energy_lo)**2)
        odd = [measured[k] for k in (1,3,5)]
        three = interval_three((infrared,infrared), *odd)
        tight = interval_three((inverse_lo,inverse_hi), *odd)
        assert cauchy > two[1] >= two[0] > cap > measured_cap >= measured[0][1]
        assert 0 <= cap - three[0] < Q(1,10**14)
        assert 0 <= measured_cap - tight[0] < Q(1,10**14)
        samples.append((multiplicity, [(infrared,infrared), *odd]))
        for side in (0,1):
            other_static[side] += multiplicity*measured[0][side]
        for idx, bound in enumerate((cauchy, two[1], cap, measured_cap)):
            upper_sums[idx] += multiplicity*bound
        print('q', x, y, 'finite two-moment cap', outs(*two), 'm_-1', outs(inverse_lo,inverse_hi),
              'static S', outs(*measured[0]), 'three-moment cap', outs(cap,cap),
              'using finite susceptibility', outs(measured_cap,measured_cap))

    def staggered(rest):
        return 3*(Q(1,4) - rest/16)

    order_lo, order_hi = staggered(other_static[1]), staggered(other_static[0])
    direct_vector = f.moment_vector(states,weights,2,2,False)
    direct = Q(3*sum(t*t for t in direct_vector), 16*64*sum(t*t for t in weights))
    assert abs(direct-(order_lo+order_hi)/2) < Q(1,10**18)
    assert Q(2765271361,10**10) < order_lo <= order_hi < Q(2765271362,10**10)
    lower_bounds = [staggered(v) for v in upper_sums]
    assert all(v > Q(cut,10**10) for v,cut in zip(lower_bounds,
               (590797902, 626046827, 1322483869, 2763825031)))
    partitions = [((0,1,2,3),), ((0,1,2),(3,)), ((0,),(1,),(2,),(3,))]
    cell_bounds = [staggered(cell_upper(samples, cells)) for cells in partitions]
    assert cell_bounds[0] < cell_bounds[1] < cell_bounds[2]
    assert abs(cell_bounds[2]-lower_bounds[2]) < Q(1,10**14)
    print('Finite torus staggered moment', outs(order_lo,order_hi))
    print('Four certified lower benchmarks', [outs(z,z) for z in lower_bounds])
    print('Nested-cell lower benchmarks', [outs(z,z) for z in cell_bounds])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
