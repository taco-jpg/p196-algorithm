#!/usr/bin/env python3
"""One saved24-edge prefix cycle against8 actual source controls; computational only."""
import argparse, hashlib, importlib, json, sys
from pathlib import Path
def main():
    ap=argparse.ArgumentParser()
    for x in ('repo','cycle','out'): ap.add_argument('--'+x,type=Path,required=True)
    ap.add_argument('--through-offset',type=int,default=126)
    a=ap.parse_args(); assert a.through_offset>=54
    sys.path.insert(0,str(a.repo/'calculation/v3_late_refill'))
    d=importlib.import_module('full_correlated_trace')
    raw=a.cycle.read_bytes(); w=json.loads(raw)
    ps,ports=w['cyclePrefixes'],w['cyclePorts']
    assert len(ps)==len(ports)==24 and {len(p) for p in ps}=={37}
    phases=[s[0] for s in w['cycleStates'][:-1]]; controls=[]
    for label,p0 in [('U0_plus_7',d.U(0)+[7]),('uniform_empty_A',d.U(0)+[16,4,7])]:
      for q,outer,k in [(0,1,0),(9,1,2),(0,2,0),(9,3,2)]:
        j=d.correlated(d.post_prefix(0,p0)+d.buffer(4),q+3,d.initial_cap())
        digits=d.digits(d.mwtm(4,j,outer,k)); contact=88*outer+79
        rows=[]; hits=[]; first=None; best=0; streaks={}
        for t in range(contact+a.through_offset+1):
          word=d.add(digits,digits[::-1]); nxt=d.digits(word)
          g=len(nxt)-len(digits); phase=(5+t)%8
          if g!=d.growth(phase) and first is None:
            first=dict(t=t,offset=t-contact,actual=g,expected=d.growth(phase))
          if t>=contact+8:
            p,C=word[:37],word[37:-37]
            assert len(word)>=74 and word==p+C+p[::-1]
            low=d.norm(p,0)[1]; u=d.norm(C,low)[1]
            matches=[i for i,z in enumerate(ps) if phases[i]==phase and p==z]
            ns={}
            for i in matches:
              n=streaks.get((i-1)%24,0)+1
              if u==ports[i]: ns[i]=n;best=max(best,n)
              hits.append(dict(t=t,offset=t-contact,cycleIndex=i,
                               actualInlet=u,requiredInlet=ports[i],matched=u==ports[i]))
            streaks=ns
            rows.append(dict(t=t,offset=t-contact,phase=phase,digitLength=len(digits),
              prefix=word[:41],actualInletAt37=u,lowExitAt37=low,actualClock=g,
              cyclePrefixMatches=matches))
          digits=nxt
        controls.append(dict(label=label,neutral=q,literalNeutral=q+3,outer=outer,
          inner=k,exactContact=contact,firstClockMismatch=first,prefixHits=hits,
          longestConsecutiveMatchingEdges=best,finalOrdinaryTime=contact+a.through_offset+1,
          finalOrdinaryDigitsLittleEndian=digits,
          observations=rows))
    result=dict(status='COMPUTATIONAL_EVIDENCE_ONLY',
      acceptedSource='180769d9d2749fa77b8ae7711dadb7da11f83234',
      cycleSha256=hashlib.sha256(raw).hexdigest(),
      sourceDataSha256=hashlib.sha256((d.BASE/'N76AssemblyMod11/Data.lean').read_bytes()).hexdigest(),
      throughOffset=a.through_offset,controls=controls,
      scope='Eight existing sources versus one saved prefix cycle; no universal exclusion, full return, or P196 verdict.')
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps([dict(label=x['label'],neutral=x['neutral'],outer=x['outer'],
      inner=x['inner'],hits=len(x['prefixHits']),matchingEdges=x['longestConsecutiveMatchingEdges'],
      firstClockMismatch=x['firstClockMismatch']) for x in controls]))
if __name__=='__main__': main()
