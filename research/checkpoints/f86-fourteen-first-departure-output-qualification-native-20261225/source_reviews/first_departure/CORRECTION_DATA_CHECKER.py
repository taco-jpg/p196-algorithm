#!/usr/bin/env python3
"""Verify only the exact metadata successor and current full-tree bindings."""
import argparse,json,pathlib,runpy
def run(before,current,evidence,remote):
    helper=runpy.run_path(str(pathlib.Path(__file__).with_name('INDEPENDENT_DATA_CHECKER.py')));fp=helper['fp'];trees=helper['git_trees']
    old={str(p.relative_to(before)):p.read_bytes() for p in before.rglob('*') if p.is_file()};new={str(p.relative_to(current)):p.read_bytes() for p in current.rglob('*') if p.is_file()}
    j=lambda p:json.loads(new[p]);checks=[]
    def eq(n,a,b):checks.append({'id':n,'pass':a==b,'actual':a,'expected':b})
    def bound(n,b,row):
        f=fp(b)
        for k in f:eq(n+'.'+k,f[k],row[k])
    modified=['EXACT_COPIES.json','AUTHOR_DATA_INPUTS.json','AUTHOR_DATA_CHECKS.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json'];added=['LOCATOR_CORRECTION.json','LOCATOR_DATA_CHECKER.js','LOCATOR_DATA_CHECKS.json']
    eq('count.before',len(old),96);eq('count.after',len(new),99);eq('paths.added',sorted(set(new)-set(old)),sorted(added));eq('paths.deleted',sorted(set(old)-set(new)),[])
    eq('paths.modified',sorted(p for p in old if new[p]!=old[p]),sorted(modified))
    for p in sorted(set(old)-set(modified)):eq('unchanged:'+p,fp(new[p]),fp(old[p]))
    correction=j('LOCATOR_CORRECTION.json');inv=correction['exact_inverse'];a=inv['old_span'].encode();b=inv['new_span'].encode()
    eq('inverse.old_unique',old['EXACT_COPIES.json'].count(a),1);eq('inverse.new_unique',new['EXACT_COPIES.json'].count(b),1)
    eq('inverse.whole_forward',fp(old['EXACT_COPIES.json'].replace(a,b)),fp(new['EXACT_COPIES.json']));eq('inverse.whole_backward',fp(new['EXACT_COPIES.json'].replace(b,a)),fp(old['EXACT_COPIES.json']))
    bound('inverse.old_binding',old['EXACT_COPIES.json'],inv['old_file']);bound('inverse.current_binding',new['EXACT_COPIES.json'],inv['current_file'])
    p=j('EXACT_COPIES.json')['providers']['Fourth'];eq('locator.current_path',p['path'],'pending/Fourth/Source.lean.txt');bound('locator.full_body',new[p['path']],p)
    oi=json.loads(old['AUTHOR_DATA_INPUTS.json']);ni=j('AUTHOR_DATA_INPUTS.json');eq('inputs.same_order',[r['path'] for r in oi['rows']],[r['path'] for r in ni['rows']])
    for a,b in zip(oi['rows'],ni['rows']):
        if a['path']=='EXACT_COPIES.json':bound('inputs.corrected',new[a['path']],b)
        else:eq('inputs.unchanged:'+a['path'],a,b)
    for name in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
        m=j(name);eq('map.paths:'+name,sorted(r['path'] for r in m['rows']),sorted(set(new)-set(m['excluded'])))
        for r in m['rows']:bound('map:'+name+':'+r['path'],new[r['path']],r)
    raw=evidence['raw_commit'];tree=evidence['packet_tree'];diff=evidence['compare']
    eq('git.commit',raw['sha'],'86bfd375d17df6295aea2c01f46fb1957249c530');eq('git.parent',[r['sha'] for r in raw['parents']],['f420645ffe127637e981d5424d641d51bb5273ba'])
    eq('git.tree',raw['tree']['sha'],'d5be683be7f6bc23432f26f40a364dd0aec98fb7');eq('git.packet',tree['sha'],'8a3f56d27b9e020b5f7e699ebd1edbb1dfa54117');eq('git.not_truncated',tree['truncated'],False)
    rows={r['path']:r for r in tree['tree'] if r['type']=='blob'};eq('git.paths',sorted(rows),sorted(new))
    for p,b in sorted(new.items()):
        r=rows[p];f=fp(b);eq('git.blob:'+p,r['sha'],f['git_blob_sha1']);eq('git.mode:'+p,r['mode'],f['mode']);eq('git.size:'+p,r['size'],f['bytes'])
    packet,sub=trees(new);eq('git.reconstructed_packet',packet,tree['sha'])
    for r in tree['tree']:
        if r['type']=='tree':eq('git.subtree:'+r['path'],sub[r['path']],r['sha'])
    root='research/checkpoints/f86-fourteen-nine-first-departure-source-20261225/'
    eq('git.exact_delta',sorted((x['filename'],x['status']) for x in diff['files']),sorted([(root+p,'modified') for p in modified]+[(root+p,'added') for p in added]))
    eq('remote.fresh_names',sorted(r['path'] for r in remote),sorted(modified+added))
    for r in remote:eq('remote.blob:'+r['path'],r['blob'],fp(new[r['path']])['git_blob_sha1'])
    for n in ['source_changes','proof_changes','public_type_changes','model_native_original_ref_actions']:eq('correction.zero:'+n,correction[n],0)
    eq('historical.early_receipt_unchanged',new['EARLY_SOURCE_READBACK.json'],old['EARLY_SOURCE_READBACK.json'])
    eq('historical.source_scope_unchanged',new['CURRENT_SOURCE_SCOPE.json'],old['CURRENT_SOURCE_SCOPE.json'])
    # The correction explicitly supersedes the early descriptive metadata coverage, not the proof bytes.
    eq('historical.current_qualification','historical bytes' in correction['historical_qualification'],True)
    for x in checks:
        for k in ['actual','expected']:
            v=x[k]
            if isinstance(v,bytes):x[k]=fp(v)
            elif len(json.dumps(v,ensure_ascii=False))>1200:x[k]={'canonical_sha256':fp(json.dumps(v,ensure_ascii=False,sort_keys=True,separators=(',',':')))['sha256']}
    failed=[x for x in checks if not x['pass']]
    return dict(schema=1,status='FAIL_INDEPENDENT_CORRECTION_DATA' if failed else 'PASS_INDEPENDENT_CORRECTION_DATA',check_count=len(checks),failed=failed,checks=checks,current_bodies=[dict(path=p,**fp(b)) for p,b in sorted(new.items())],exact_delta=diff['files'],correction_summary={'parent':correction['parent'],'field':'EXACT_COPIES.json.providers.Fourth.path','old':correction['finding']['old'],'current':correction['finding']['current'],'only_five_metadata_modifications_and_three_additions':True,'current_source_audit_types_unchanged':True,'historical_early_five_qualification':'Four early proof/audit/scope/note bodies remain current-exact; the fifth EXACT_COPIES metadata body changed only its locator. The old early-five unchanged assertion is read as an original-freeze record, explicitly superseded by LOCATOR_CORRECTION.'})
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('before');p.add_argument('current');p.add_argument('transport');p.add_argument('out');a=p.parse_args();t=json.loads(pathlib.Path(a.transport).read_text());r=run(pathlib.Path(a.before),pathlib.Path(a.current),t['evidence'],t['readbacks']);pathlib.Path(a.out).write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n');print(json.dumps({'status':r['status'],'checks':r['check_count'],'failed':r['failed']}))
