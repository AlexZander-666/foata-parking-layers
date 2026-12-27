"""Check the command-line count beyond CPython's default decimal conversion cap."""
from math import comb
from pathlib import Path
import json, subprocess, sys
def read_integer(text):
    value = 0
    for ch in text:
        value = value * 10 + int(ch)
    return value
for n in [1, 7152, 7153]:
    exact = comb(2*n,n)//(n+1)
    sizes = {1:1,7152:4300,7153:4301}
    assert 10**(sizes[n]-1) <= exact < 10**sizes[n]
    try:
        json.dumps(dict(count=exact))
        native = 'ok'
    except ValueError:
        native = 'digit cap'
    print(n, sizes[n], native, flush=True)
    if n == 7152:
        continue
    p = ','.join(map(str,range(1,n+1)))
    run = subprocess.run([sys.executable,'-IB',str(Path(__file__).with_name('solver.py')),p,p],
                         capture_output=True,text=True,check=True)
    result = json.loads(run.stdout,parse_int=read_integer)
    assert result['count']==exact and result['least']==[1]*n
    print('exact CLI ok',n,flush=True)
