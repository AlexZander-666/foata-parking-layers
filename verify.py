"""Deterministic, one-thread, fresh local compilation and kernel replay.
Use python3 -IB verify.py OUT --packages DIR --toolchain DIR, from this folder.
The cached dependencies are read-only. OUT must be a new directory below the bundle.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, platform, re, shutil, subprocess, sys, time, tomllib
BASE=Path(__file__).resolve().parent
ALLOWED={'propext','Classical.choice','Quot.sound'}
DECL=r'^(?:@\[[^\n\]]*\] )?(abbrev|def|theorem) ([^ (\n:]+)'
REPORT=r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$"
def require(t,why):
    if not t: raise ValueError(why)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def parse(raw,targets):
    reports=re.findall(REPORT,raw,re.M)
    require([x[0] for x in reports]==targets, 'missing, duplicate, changed order or truncated result')
    axioms=set()
    for k,v in reports:
        if v.strip(): axioms.update(a.strip() for a in v.split(','))
    require(axioms<=ALLOWED, 'unexpected axioms '+str(axioms-ALLOWED))
    return sorted(axioms)
def negative():
    good="'t' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'u' does not depend on any axioms\n"
    require(set(parse(good,['t','u']))==ALLOWED,'positive parser check')
    for v in [good.replace('Quot.sound','sorryAx'),good.replace(']',''),good.split("'u'")[0],good+good]:
        try: parse(v,['t','u'])
        except ValueError: continue
        raise ValueError('bad audit report accepted')
def check_audit(raw,targets):
    ax=parse(raw,targets)
    # The literal colon may directly follow a name. Check names in printed order.
    sections=re.findall(r'^(?:@\[reducible\] )?(?:def )?(Parking53\.\w+) ',raw,re.M)
    require(sections==targets, "type records")
    golden=BASE/'expected.audit'
    require(raw.encode()==golden.read_bytes(),'type, body or axiom output differs from reference')
    return ax

def controls(raw,targets):
    def change(line,old,new):
        original=next(a for a in raw.splitlines() if a.startswith(line))
        assert old in original
        return raw.replace(original, original.replace(old,new,1),1)
    bad=[change('def Parking53.rows ', 'Finset', 'List'),
         change('Parking53.fp_apply ', 'Fin n', 'Fin 1'),
         change('Parking53.classification ', 'Contract n', 'Contract 1'),
         re.sub(r'^Parking53.classification .*?\n','',raw,flags=re.M),
         raw+raw, raw[:-50],raw.replace('Quot.sound','sorryAx',1)]
    for n,v in enumerate(bad):
        require(v!=raw,'unchanged negative fixture')
        try: check_audit(v,targets)
        except ValueError: continue
        raise ValueError('accepted bad record '+str(n))
    print('Rejected three changed types, omission, duplicate, truncation and wrong axiom',flush=True)

def main():
    os.umask(0o077)
    ap=argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--packages',type=Path,default=Path.home()/'.cache/spark-lean-validation-cdea998e26b1/packages')
    ap.add_argument('--toolchain',type=Path,default=Path.home()/'.cache/spark-lean-toolchain/lean-4.33.1-linux_aarch64')
    args=ap.parse_args()
    src=BASE/'Formal'; dest=(BASE/args.out).resolve()
    require(dest.is_relative_to(BASE) and not dest.is_relative_to(src),'out of scope')
    dest.mkdir(exist_ok=False,parents=True)
    pkg=args.packages.resolve(strict=True); tc=args.toolchain.resolve(strict=True)
    require(sorted(x.name for x in src.rglob('*.lean') if '.lake' not in x.parts)==['Audit.lean','P53.lean','Targets.lean'],'unexpected module')
    items=['Targets.lean','P53.lean','Audit.lean','lean-toolchain','lakefile.toml','lake-manifest.json']
    initial={x:sha(src/x) for x in items}
    for x in items:
        require(not (src/x).is_symlink(),'symlink in source')
        shutil.copyfile(src/x,dest/x)
    ts=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
    print('START',ts(),platform.machine(),platform.system(),sys.version.split()[0],flush=True)
    print('files',json.dumps(initial,sort_keys=True),flush=True)
    cmdlog=dest/'commands.jsonl'
    env={**os.environ,'PATH':str(tc/'bin')+':'+os.environ['PATH'],'TMPDIR':str(dest),
        'GIT_OPTIONAL_LOCKS':'0','LEAN_NUM_THREADS':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1'}
    for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_CACHE_DIR','LAKE_ARTIFACT_CACHE'):
        env.pop(key, None)
    (dest/'cache').mkdir()
    env['LAKE_CACHE_DIR']=str(dest/'cache')
    env['LAKE_ARTIFACT_CACHE']='false'
    def run(tag,*cmd):
        start=time.monotonic(); at=ts()
        print('RUN',at,tag,list(map(str,cmd)),flush=True)
        result=subprocess.run(cmd,text=True,env=env,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (dest/(tag+'.log')).write_text(result.stdout)
        with cmdlog.open('a') as o:
            print(json.dumps(dict(utc=at,command=list(map(str,cmd)),exit=result.returncode,
                 seconds=round(time.monotonic()-start,3),log=tag+'.log')),file=o)
        if result.returncode:
            print(result.stdout[:2400],flush=True);result.check_returncode()
        return result.stdout
    cfg=tomllib.loads((dest/'lakefile.toml').read_text())
    lock=json.loads((dest/'lake-manifest.json').read_text())
    require(cfg['name']==lock['name'] and cfg['defaultTargets']==['P53'],'Lake project')
    pins={d['name']:d for d in lock['packages']}
    require(len(pins)==len(lock['packages']),'duplicate package')
    for d in cfg['require']:
        require(d['rev']==pins[d['name']]['rev'] and d['git']==pins[d['name']]['url'],'Lake dependency')
    version=run('lean-version','lean','--version')
    require('version '+(dest/'lean-toolchain').read_text().strip().split(':v')[1]+',' in version,'Lean version')
    run('lake-version','lake','--version')
    print(version.strip(),flush=True)
    dirs=[str(dest)]
    for name,d in pins.items():
        require(re.fullmatch('[A-Za-z0-9_]+',name) and d['type']=='git','unexpected dependency')
        root=pkg/name; obj=root/'.lake/build/lib/lean'
        if not obj.is_dir(): print('No compiled cache for',name,'(must be unused by this closure)', flush=True)
        git=['git','--no-optional-locks','-c','core.fsmonitor=false','-C',str(root)]
        require(run('rev-'+name,*git,'rev-parse','HEAD').strip()==d['rev'],'wrong rev '+name)
        require(not run('clean-'+name,*git,'status','--porcelain','--untracked-files=no',
          '--ignore-submodules=all').strip(),'tracked changes '+name)
        if obj.is_dir(): dirs.append(str(obj))
    env['LEAN_PATH']=os.pathsep.join(dirs)
    srcText=(dest/'P53.lean').read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|set_option|opaque|extern)\b','\n'.join((dest/x).read_text() for x in items if x.endswith('.lean'))),'source gate')
    entries=re.findall(DECL,srcText,re.M)
    targets=['Parking53.'+x for _,x in entries]
    require(len(targets)==len(set(targets)) and 'Parking53.classification' in targets,'targets')
    require(re.findall(r'^#print axioms (\S+)$',(dest/'Audit.lean').read_text(),re.M)==targets,'audit mismatch')
    negative()
    print('Parser controls PASS (multiline, wrong axiom, truncation, omission, duplicate)',flush=True)
    run('build','lean','-j1','-DwarningAsError=true','-o','P53.olean','P53.lean')
    raw=run('audit','lean','-j1','-DwarningAsError=true','-o','Audit.olean','Audit.lean')
    ax=check_audit(raw,targets)
    controls(raw,targets)
    contract=run('targets','lean','-j1','-DwarningAsError=true','-o','Targets.olean','Targets.lean')
    parse(contract,['Checked.Full', 'Checked.Count', 'Checked.Total', 'Checked.Coordinates', 'Checked.Paths', 'Checked.Reachable', 'Parking53.classification', 'Parking53.forward_count', 'Parking53.total_count', 'Parking53.coordinate_description', 'Parking53.attainable_paths', 'Parking53.attainable_counts'])
    require(contract.encode()==(BASE/'expected.targets').read_bytes(),'contract audit drift')
    print('AXIOMS',ax,'total',len(entries),'theorems',sum(t=='theorem' for t,_ in entries),flush=True)
    for mod in ['P53','Audit','Targets']:
        raw=run('replay-'+mod,'leanchecker','--verbose',mod)
        require(raw.splitlines()==['replaying '+mod],'module replay check '+raw[:200])
    require(initial=={x:sha(dest/x) for x in items}=={x:sha(src/x) for x in items},'source drift')
    summary=dict(status='PASS',files=initial,toolchain=version.strip(),declarations=len(entries),
            theorems=sum(t=='theorem' for t,_ in entries),axioms=ax,checked=['P53','Audit','Targets'],finish=ts())
    (dest/'result.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    print('PASS',summary['finish'],flush=True)
if __name__=='__main__':main()
