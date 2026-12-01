# Simulation figure: sum − true (%) for each displacement level (physical dose and EQD2)
import csv, sys
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = sys.argv[1] if len(sys.argv) > 1 else '.'
plt.rcParams['font.size'] = 18

rows = list(csv.DictReader(open(f'{HERE}/results_per_run.csv')))
LV = ['small', 'medium', 'large']
data = {(lv, k): [] for lv in LV for k in ('phys', 'eqd2')}
for r in rows:
    lv = r['displacement_level']
    te, se = float(r['true_D2cc(T)_EQD2']), float(r['sum_D2cc_EQD2'])
    tp, sp = float(r['true_D2cc(T)_Gy']), float(r['sum_D2cc_Gy'])
    data[(lv, 'eqd2')].append(100 * (se - te) / te)
    data[(lv, 'phys')].append(100 * (sp - tp) / tp)

NAVY, GRAYB, RED = '#00316B', '#8FA3BF', '#B23A3A'
fig, ax = plt.subplots(figsize=(4.85, 3.95), dpi=220)
ax.axhspan(-7.5, 0, color='#F6E3E3', zorder=0)
ax.axhline(0, color='#1B2A3A', lw=1.2, zorder=1)
pos = []
for i, lv in enumerate(LV):
    for j, (k, c) in enumerate((('phys', GRAYB), ('eqd2', NAVY))):
        x = i + (j - 0.5) * 0.36
        bp = ax.boxplot(data[(lv, k)], positions=[x], widths=0.28, whis=(0, 100), patch_artist=True,
                        medianprops=dict(color='white', lw=2), boxprops=dict(facecolor=c, edgecolor=c),
                        whiskerprops=dict(color=c, lw=1.5), capprops=dict(color=c, lw=1.5), showfliers=False)
ax.set_xticks(range(3))
ax.set_xticklabels(['Small', 'Medium', 'Large'])
ax.set_ylabel('Sum − true (%)')
ax.set_ylim(-7, 3.5)
ax.set_yticks([-6, -4, -2, 0, 2])
ax.set_xlim(-0.6, 2.6)
ax.text(-0.5, -6.6, 'Sum under-estimates', color=RED, ha='left', va='bottom', fontsize=18)
from matplotlib.patches import Patch
ax.legend(handles=[Patch(color=GRAYB, label='Physical dose'), Patch(color=NAVY, label='EQD2')],
          loc='lower center', bbox_to_anchor=(0.5, 1.0), fontsize=18, frameon=False, ncol=2, handlelength=1.0, columnspacing=1.0)
for s in ('top', 'right'):
    ax.spines[s].set_visible(False)
fig.tight_layout()
fig.savefig(f'{HERE}/fig_sum_minus_true.png', dpi=220)
for lv in LV:
    for k in ('phys', 'eqd2'):
        a = np.array(data[(lv, k)])
        print(lv, k, 'min %.2f%% max %.2f%% median %.2f%%' % (a.min(), a.max(), np.median(a)))
