# Simulation of D2cc summation (a mathematical model; no patient data are used) 2026-11-28
#
# Dose: Ir-192, TG-43 point-source approximation  D(r) ∝ S_K·Λ·(r0/r)^2·g_P(r) (anisotropy taken as 1);
#   near the source r is replaced by r_eff = max(r, 0.2 cm) in both the inverse-square term and g_P
#   g_P(r): CLRP TG-43 database v2, point-source values for the Nucletron microSelectron-v2 HDR source (gr_microSelectron_v2.csv)
#   Source: Safigholi H, et al. Update of the CLRP Monte Carlo TG-43 parameter database for high-energy
#         brachytherapy sources. Med Phys 2023. (https://physics.carleton.ca/clrp/egs_brachy/seed_database/Ir192_HDR/microSelectron_v2)
#   S_K·Λ cancels out because the dose is normalized at Point A.
# Applicator (dwell positions mimicking tandem and ovoids):
#   Coordinates in cm. z = uterine axis (superior is positive, cervical os at z=0), x = left-right, y = anterior-posterior (anterior is positive).
#   Tandem: x=0, y=0, z=0.5-5.5 (0.5 cm spacing, 11 positions, weight 1)
#   Ovoids: (±1.5, 0, 0) (1 position each, weight OVOID_W)
#   Point A: (±2, 0, 2). All doses are normalized so that the mean of left and right is 7 Gy. 4 fractions.
# Rectal wall: a tube along z with central axis (x=0, y=RECT_Y). Inner radius 1.2 cm, outer radius 1.5 cm, from z=-4.
#   Divided into 0.01 cm³ pieces (72 equal parts around the circumference × 22 steps along the length); the dose of each piece is the value at one representative point (mid-angle, mid-z, and the radius that splits the ring area in half). k = 2 cm³ = 200 pieces.
# Displacement: in each fraction the rectum rotates about its own axis (φ) and is translated superior-inferior by dz, left-right by dx and anterior-posterior by dy (rigid shift/rotation).
#   Because this is a model, the correspondence of the pieces is known exactly (no DIR error). True total = for each piece, add the 4 fractions.
# Compared: Σ D2cc (sum of D2cc), D2cc(T) (true value), Σ M2cc (upper bound of Theorem 2), Σ D0.5cc (upper bound of Theorem 3(iv) in the clinical form clinical_n: for 4 fractions, the sum of the D0.5cc of each fraction).
#   EQD2 (α/β = 3 Gy) is converted per piece and per fraction before summing.
import csv, json, math, sys
import numpy as np

HERE = sys.argv[1] if len(sys.argv) > 1 else '.'
rng = np.random.default_rng(20261128)

# ---- g_P(r)
R, GP = [], []
with open(f'{HERE}/gr_microSelectron_v2.csv') as f:
    for row in csv.DictReader(f):
        R.append(float(row['r_cm'])); GP.append(float(row['gP']))
R, GP = np.array(R), np.array(GP)
def g(r):
    return np.interp(r, R, GP)          # linear interpolation in the 0.2-20 cm table (end values outside the range)

# ---- Sources
OVOID_W = 3.0
src = [((0.0, 0.0, z), 1.0) for z in np.arange(0.5, 5.51, 0.5)]
src += [((-1.5, 0.0, 0.0), OVOID_W), ((1.5, 0.0, 0.0), OVOID_W)]
SP = np.array([s for s, _ in src]); SW = np.array([w for _, w in src])

def dose_raw(P):
    """P: (M,3) cm → relative dose"""
    d = np.zeros(len(P))
    for s, w in zip(SP, SW):
        r = np.linalg.norm(P - s, axis=1)
        r = np.maximum(r, 0.2)
        d += w * g(r) / r**2
    return d

A = np.array([[-2.0, 0.0, 2.0], [2.0, 0.0, 2.0]])
NORM = 7.0 / dose_raw(A).mean()
def dose(P):
    return NORM * dose_raw(P)

# ---- Rectal wall (0.01 cm³ pieces)
RECT_Y = float(sys.argv[2]) if len(sys.argv) > 2 else -3.2
R_IN, R_OUT = 1.2, 1.5
NTH, NZ = 72, 22
V = 0.01
DZ = V * NTH / (math.pi * (R_OUT**2 - R_IN**2))
Z0 = -4.0
RC = math.sqrt((R_IN**2 + R_OUT**2) / 2)          # radius that splits the ring area into two equal halves
th = (np.arange(NTH) + 0.5) * 2 * math.pi / NTH   # θ=π/2 is anterior (applicator side)
zz = Z0 + (np.arange(NZ) + 0.5) * DZ
TH, ZZ = np.meshgrid(th, zz, indexing='ij')
TH, ZZ = TH.ravel(), ZZ.ravel()
N = len(TH)
K, K1, K05 = 200, 100, 50                           # number of pieces in 2 cm³, 1 cm³, 0.5 cm³

def positions(phi=0.0, dx=0.0, dy=0.0, dz=0.0):
    t = TH + phi
    return np.stack([RC * np.cos(t) + dx, RECT_Y + RC * np.sin(t) + dy, ZZ + dz], axis=1)

def eqd2(d, ab=3.0):
    return d * (d + ab) / (2.0 + ab)

def Dk(d, k):  # k-th largest
    return np.sort(d)[::-1][k - 1]

def Mk(d, k):  # mean of the k largest
    return np.sort(d)[::-1][:k].mean()

def evaluate(fr):
    """fr: dose of each fraction (the order of the pieces is fixed to the tissue) → results for physical dose and EQD2"""
    out = {}
    for name, f in (('phys', lambda x: x), ('eqd2', eqd2)):
        ds = [f(d) for d in fr]
        T = np.sum(ds, axis=0)
        out[name] = dict(sum_D2cc=sum(Dk(d, K) for d in ds), true_D2cc=Dk(T, K),
                         sum_M2cc=sum(Mk(d, K) for d in ds), sum_D05cc=sum(Dk(d, K05) for d in ds),
                         sum_D1cc=sum(Dk(d, K1) for d in ds))
    return out

def check(res, label):
    """Check, for every run, only the two upper bounds on the true D2cc (Σ M2cc: Theorem 2; Σ D0.5cc: clinical_n),
    with a tolerance of 1e-9; stop with an error if one is violated (explicit checks, so they also run under python -O)"""
    for nm, r in res.items():
        if not r['true_D2cc'] <= r['sum_M2cc'] + 1e-9:
            raise AssertionError((label, nm, 'Theorem 2 violated', r))
        if not r['true_D2cc'] <= r['sum_D05cc'] + 1e-9:
            raise AssertionError((label, nm, 'upper bound of Theorem 3 violated', r))

# ---- (a) No displacement
d0 = dose(positions())
res_a = evaluate([d0] * 4)
check(res_a, 'a')
for nm, r in res_a.items():
    if not abs(r['sum_D2cc'] - r['true_D2cc']) < 1e-9:
        raise AssertionError(('not equal with no displacement', r))

# ---- (b) With displacement (random)
LEVELS = [('small', 2.0, 5.0), ('medium', 5.0, 15.0), ('large', 10.0, 30.0), ('extra-large 1', 15.0, 45.0), ('extra-large 2', 20.0, 60.0), ('extra-large 3', 30.0, 90.0), ('extra-large 4', 40.0, 180.0)]   # translation ±a mm (anterior-posterior ±a/2), rotation ±b degrees
NTRIAL = 2000
summary = {'(a) no displacement':{nm: {k_: float(v) for k_, v in r.items()} for nm, r in res_a.items()}}
scatter = []
examples = {}
for name, a_mm, b_deg in LEVELS:
    a, b = a_mm / 10.0, math.radians(b_deg)
    rows = []
    for t in range(NTRIAL):
        fr = []
        for _ in range(4):
            fr.append(dose(positions(phi=rng.uniform(-b, b), dx=rng.uniform(-a, a),
                                     dy=rng.uniform(-a / 2, a / 2), dz=rng.uniform(-a, a))))
        res = evaluate(fr)
        check(res, (name, t))
        rows.append(res)
        scatter.append((name, res['eqd2']['true_D2cc'], res['eqd2']['sum_D2cc'],
                        res['phys']['true_D2cc'], res['phys']['sum_D2cc']))
    s = {}
    for nm in ('phys', 'eqd2'):
        diff = np.array([r[nm]['true_D2cc'] - r[nm]['sum_D2cc'] for r in rows])     # positive = the sum under-estimates
        rel = np.array([(r[nm]['true_D2cc'] - r[nm]['sum_D2cc']) / r[nm]['true_D2cc'] for r in rows])
        i = int(np.argmax(diff))
        s[nm] = dict(under_frac=float((diff > 1e-9).mean()), under_max_Gy=float(diff.max()),
                     under_max_pct=float(100 * rel[i]), under_pct_max=float(100 * rel.max()), over_max_Gy=float(-diff.min()),
                     mean_diff_Gy=float(diff.mean()),
                     worst=dict({k_: float(v) for k_, v in rows[i][nm].items()}),
                     M2cc_ok=1.0, D05cc_ok=1.0)
    summary[f'(b) {name} ±{a_mm:g} mm, ±{b_deg:g}°'] = s

with open(f'{HERE}/results_summary.json', 'w') as f:
    json.dump(dict(setting=dict(norm_A_Gy=7.0, fractions=4, rect_y_cm=RECT_Y, ovoid_weight=OVOID_W,
                                voxel_cc=V, k=K, dz_cm=DZ, n_voxels=N, trials=NTRIAL, seed=20261128),
                   summary=summary), f, ensure_ascii=False, indent=1)
with open(f'{HERE}/results_per_run.csv', 'w') as f:
    w = csv.writer(f)
    w.writerow(['displacement_level', 'true_D2cc(T)_EQD2', 'sum_D2cc_EQD2', 'true_D2cc(T)_Gy', 'sum_D2cc_Gy'])
    for row in scatter:
        w.writerow([row[0]] + [f'{x:.4f}' for x in row[1:]])
print(json.dumps(summary, ensure_ascii=False, indent=1))
