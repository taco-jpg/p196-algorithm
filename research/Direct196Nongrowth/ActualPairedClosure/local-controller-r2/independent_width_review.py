#!/usr/bin/env python3
"""Independent data-only review of six exact Actual20 R2 width proof spans."""
import argparse, hashlib, json, pathlib, re

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def dumps(x): return (json.dumps(x, indent=2, ensure_ascii=False) + '\n').encode()

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--packet',type=pathlib.Path,required=True)
    ap.add_argument('--original',type=pathlib.Path,required=True); ap.add_argument('--output',type=pathlib.Path,required=True)
    args=ap.parse_args(); checks=[]
    def check(name,ok,evidence=None):
        row={'name':name,'passed':bool(ok)}
        if evidence is not None: row['evidence']=evidence
        checks.append(row)
        if not ok: raise ValueError(name)
    raw=args.packet.read_bytes(); p=json.loads(raw)
    check('Exact genuine Root R2 packet',pin(raw)=={'bytes':62158,'sha256':'0c9338f832efc6c0679005f0501a43e79d09fdc1caa1c04d00b7a2fb98ecc346','git_blob':'577de10fea384c26646ba58b6433158425bfa1cb'})
    root=args.original/'frozen-inputs'; oldplan=json.loads((root/'provenance/NEW20_FULL22_PLAN.json').read_bytes())
    oldinv=json.loads((root/'provenance/ACCEPTED_OLD57_INPUTS.json').read_bytes())
    check('Exact20 current targets and22 complete endpoints',len(oldplan['modules'])==20 and sum(x['full_endpoint_count'] for x in oldplan['modules'])==22)
    check('Six spans in exactly two current source modules',len(p['changes'])==len(p['current_sources'])==2 and sum(len(x['patches']) for x in p['changes'])==6)
    check('Three observed spans and three preventive spans remain distinguished',p['observed_failure_spans']==3 and p['preventive_identical_pattern_spans']==3)
    check('No prior claimed native success',p['native_processes']==0 and p['status']=='SOURCE_ONLY_PRE_NATIVE')
    expected_names=['ElevenSixFourteenQSixteenFiveNineContinuation','ElevenSixFourteenQSixteenFiveNineThirteen']
    result_rows=[]
    for change,stem in zip(p['changes'],expected_names):
        rel='targets/'+stem+'/source.lean.txt'; check('Exact changed source path '+stem,change['file']==rel)
        old=(root/rel).read_text(); new=p['current_sources'][rel]['content']
        check('Original actual R1 full source '+stem,pin(old)==change['old'])
        check('Current complete R2 source '+stem,pin(new)==change['current']=={k:p['current_sources'][rel][k] for k in ['bytes','sha256','git_blob']})
        forward=old
        for i,(row,hyp) in enumerate([('u','hcU'),('T','hcT'),('R','hcR')]):
            patch=change['patches'][i]; symbol=['U','T','R'][i]
            before=f'  have w{symbol} : nextWidth {row} L = L := by simp [nextWidth,{hyp}]'
            after=f'  have w{symbol} : nextWidth {row} L = L := by\n    unfold nextWidth\n    exact if_pos (show carry {row} L = 0 from {hyp})'
            check('Exact allowed proof replacement '+stem+'/'+symbol,patch=={'before':before,'after':after,'count':1})
            check('Unique original/current span '+stem+'/'+symbol,old.count(before)==new.count(after)==1 and before not in new)
            forward=forward.replace(before,after)
        check('Whole forward construction '+stem,forward==new)
        inverse=new
        for patch in reversed(change['patches']):inverse=inverse.replace(patch['after'],patch['before'])
        check('Whole inverse and no outside edits '+stem,inverse==old)
        theorem=re.search(r'^theorem (actual196_[A-Za-z0-9_]+)',old,re.M)
        check('One complete actual public endpoint located '+stem,theorem is not None)
        public_name=theorem.group(1); proof=old.index(':= by',theorem.start())
        first_edit=min(old.index(x['before']) for x in change['patches'])
        check('All edits lie inside actual public proof '+stem,proof<first_edit and old[:proof+5]==new[:proof+5])
        check('Unchanged13-argument actual premise header '+stem,all(x in old[theorem.start():proof] for x in ['(t : Nat)','(d : Nat → Nat)','(L : Nat)','(hd : Canonical','(hL : 6 ≤ L)','(hp :','(hcU :','(hcT :','(hcR :','(hcQ :','(hcS :','(hcZ :','(hpal :']))
        body=new[new.index(':= by',theorem.start())+5:]
        check('Actual local row aliases are present before repaired widths '+stem,all(body.index(x)<body.index('  have wU') for x in ['let u := columnSum d L','let T := nextColumns u L','let R := nextColumns T L']))
        for s in ['(hcU : carry (columnSum d L) L = 0)','(hcT : carry (nextColumns (columnSum d L) L) L = 0)','(hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)']:
            check('Existing clock premise gives definitional row equality '+stem+'/'+s.split(' :')[0],s in old[theorem.start():proof])
        audit_rel='targets/'+stem+'/ImportedAudit.lean.txt'; audit=(root/audit_rel).read_bytes(); declared=p['unchanged_audits'][audit_rel]
        check('Full expanded audit unchanged '+stem,audit==declared['content'].encode() and pin(audit)=={k:declared[k] for k in ['bytes','sha256','git_blob']})
        row=next(x for x in oldplan['modules'] if x['module'].endswith('.'+stem))
        check('Original source/audit plan pins match actual R1 '+stem,pin(old)=={k:row['source'][k] for k in ['bytes','sha256','git_blob']} and pin(audit)=={k:row['audit'][k] for k in ['bytes','sha256','git_blob']})
        check('Original endpoint metadata remains literal '+stem,pin((root/'targets'/stem/'ENDPOINTS.json').read_bytes())=={k:row['endpoints_file'][k] for k in ['bytes','sha256','git_blob']})
        result_rows.append({'module':row['module'],'endpoints':row['endpoints'],'full_endpoint_count':row['full_endpoint_count'],'original_source':pin(old),'current_source':pin(new),'audit':pin(audit),'argument_count':13})
    foundation='P196.Foundations.LychrelDigitSums'; foundation_raw=(args.original/'packet/work'/pathlib.Path(*foundation.split('.'))).with_suffix('.lean').read_bytes()
    check('Accepted Foundation actual source pin',pin(foundation_raw)=={k:oldinv['modules'][foundation]['source'][k] for k in ['bytes','sha256','git_blob']})
    definition='def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1'
    check('Exact nextWidth API reduces to a zero-carry conditional',definition in foundation_raw.decode())
    full_audits=[]
    for row in oldplan['modules']:
        stem=row['module'].split('.')[-1]; audit=(root/'targets'/stem/'ImportedAudit.lean.txt').read_bytes()
        check('Whole unchanged audit inventory '+stem,pin(audit)=={k:row['audit'][k] for k in ['bytes','sha256','git_blob']})
        full_audits.append({'module':row['module'],'count':row['full_endpoint_count'],'audit':pin(audit)})
    log=args.original/'run/modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/evidence/compile.log'
    receipt=args.original/'run/modules/00-ElevenSixFourteenQSixteenFiveNineContinuation/evidence/compile.json'
    lb=log.read_bytes(); rc=json.loads(receipt.read_bytes()); errors=[x for x in lb.decode().splitlines() if ': error:' in x]
    check('Cached original compile log exact',pin(lb)['bytes']==p['failure_log']['bytes'] and pin(lb)['sha256']==p['failure_log']['sha256'])
    check('Cached original failed receipt exact',rc==p['failure_receipt'] and rc['exit_code']==1 and rc['status']=='FAIL')
    check('Exactly observed original width locations',len(errors)==3 and all(any(f':{n}:' in x for x in errors) for n in [445,446,447]),errors)
    findings=[
      'The six replacements are complete exact reversible proof-body edits; both actual public statements and all22 expanded audit endpoints are unchanged.',
      'Unfolding nextWidth produces if carry row L =0 then L else L+1; if_pos closes it with the existing zero-carry premise.',
      'The explicit show permits definitional reduction of the actual local u/T/R aliases. No carry premise is added.',
      'All downstream admissibility, complete parent conclusions, selected indices, boundary alternatives and proof statements remain byte-identical.',
      'Only the three first-module width spans failed in the cached original run. The other module receives the identical preventive normalization; no failure there is asserted.',
      'The original attempt accepted zero new modules; old57 remain accepted copy suppliers, not targets.',
      'This report is independent source/API/byte review only. It does not claim that Lean compiled the repaired source or that any new endpoint is accepted.',
      'No native, provider-original or ref action was performed by this checker.'
    ]
    report={'schema':'p196-actual20-r2-independent-width-source-review-v1','status':'PASS_SOURCE_DELTA_API_AUDIT_UNCHANGED_NATIVE_PENDING','packet':pin(raw),'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'modules':result_rows,'all22_audits':full_audits,'original':p['previous_original'],'original_archive':p['original_archive'],'native_processes':0,'provider_original_requests':0,'source_edits_by_reviewer':0}
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_bytes(dumps(report))
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'report':pin(args.output.read_bytes())}))

if __name__=='__main__':main()
