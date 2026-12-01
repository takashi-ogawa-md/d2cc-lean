import json, sys
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
HERE=sys.argv[1]
plt.rcParams['font.size']=15
d=json.load(open(f'{HERE}/results_summary.json'))['summary']
xs=[0]+[int(k[:-2]) for k in d if k.endswith('mm')]
ue=[0]+[100*d[k]['eqd2']['under_frac'] for k in d if k.endswith('mm')]
up=[0]+[100*d[k]['phys']['under_frac'] for k in d if k.endswith('mm')]
me=[0]+[d[k]['eqd2']['under_pct_max'] for k in d if k.endswith('mm')]
NAVY,GRAYB,RED='#00316B','#8FA3BF','#B23A3A'
fig,ax=plt.subplots(figsize=(4.85,3.95),dpi=220)
ax.plot(xs,ue,'-o',color=NAVY,lw=2.6,ms=5,label='Proportion under-estimated (EQD2)',zorder=3)
ax.plot(xs,up,'-o',color=GRAYB,lw=2,ms=4,label='Proportion under-estimated (physical dose)',zorder=2)
i=max(range(len(ue)),key=lambda j:ue[j])
ax.annotate(f'Highest at ±{xs[i]} mm',(xs[i],ue[i]),xytext=(1.0,92),color=NAVY,fontsize=14,fontweight='bold',arrowprops=dict(arrowstyle='->',color=NAVY))
ax.set_ylim(0,100); ax.set_xlim(-0.5,20.5); ax.set_xticks(range(0,21,4))
ax.set_xlabel('Displacement level per fraction (± mm)'); ax.set_ylabel('Runs under-estimated (%)')
ax.spines[['top']].set_visible(False)
ax2=ax.twinx()
ax2.plot(xs,me,'--s',color=RED,lw=2,ms=4,label='Maximum under-estimate (EQD2, %)')
ax2.set_ylim(0,20); ax2.set_ylabel('Maximum under-estimate (%)',color=RED); ax2.tick_params(axis='y',colors=RED)
ax2.spines[['top']].set_visible(False); ax2.spines['right'].set_color(RED)
ax.text(20.3,ue[-1]-12,'Proportion (EQD2)',color=NAVY,fontsize=12,ha='right',fontweight='bold')
ax.text(20.3,up[-1]+5,'Proportion (physical)',color='#6C819F',fontsize=11,ha='right')
ax2.text(3.0,0.5,'Max. under-estimate (right axis)',color=RED,fontsize=9,ha='left',va='bottom')
fig.tight_layout(); fig.savefig(f'{HERE}/fig_displacement_and_underestimate.png',facecolor='white')
