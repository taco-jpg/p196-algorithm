from pathlib import Path
import hashlib, json, re

ROOT=Path('/workspace/scratch/494839441414')
A=ROOT/'frontier_pending/phase11_six_four_future/packet'
B=ROOT/'runtime_pending/actual_continuation/phase11_six_four_future'
OUT=ROOT/'runtime_pending/checkpoint266/phase11_future_independent_peer'
assert not OUT.exists(), 'Inspect the existing review instead of replacing it.'
def pin(b): return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
checks=[]
def ck(label,value):
    checks.append({'check':label,'pass':bool(value)})
    assert value,label
handoff=read(A/'HANDOFF.json'); api=read(A/'API.json'); index=read(A/'INDEX.json')
ck('exact author handoff',pin((A/'HANDOFF.json').read_bytes())['git_blob']=='1ddadeff57c0019b5396f45e3e7e32155fb6be10')
ck('exact full source API',pin((A/'API.json').read_bytes())==handoff['api'])
ck('author index exact',pin((A/'INDEX.json').read_bytes())==handoff['index'])
for row in index['files']:
    ck('author full bytes '+row['path'],pin((A/row['path']).read_bytes())=={k:row[k] for k in ['git_blob','bytes','sha256']})
ck('complete contract counts',api['counts']=={'own':13,'called':20,'whole_sources':20,'prints':7})
texts={x['module']:x for x in api['whole_sources']}
for module,row in texts.items():
    ck('whole source pin '+module,pin(row['source_text'].encode())==row['pin'])
    ck('whole source retained file '+module,pin((A/row['path']).read_bytes())==row['pin'])
for row in api['own']+api['called']:
    label=row['module']+'.'+row['name']; span=row['span']
    ck('complete declaration span '+label,texts[row['module']]['source_text'][span['char_start']:span['char_end']]==row['full'])
    ck('type/body partition '+label,row['full']==row['type']+row['separator']+row['body'])
    for part in ['full','type','body']:ck(part+' bytes '+label,pin(row[part].encode())==row[part+'_pin'])
cfg=read(B/'CONFIG.json'); projection=read(B/'PROJECTION.json'); imports=read(B/'IMPORTS.json')
auth=read(B/'AUTHENTICATION.json'); accepted=read(B/'ACCEPTED_ORIGINALS.json')
ck('native source identities',[x['pin']['git_blob'] for x in cfg['sources']]==['22da7b9163fb9cec859cd16c0285e98452ea3412','dd02b66c8b8674c57cd7a78fccb1424c0a503d8b'])
ck('actual scope',cfg['scope']=={'subjects':2,'original_imports':85,'total_modules':87,'prints':7,'old_source_compiles':0,'original_endpoint_requests':0})
ck('exact unchanged process limits',cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1})
ck('85 retained rows unchanged',len(imports['installed'])==85 and projection['accepted_rows']==imports['installed'])
for row in imports['installed']:
    path=Path(row['path']);ck('accepted raw identity '+row['module'],pin(path.read_bytes())==row['object'] and path.stat().st_mode&0o222==0)
order=projection['dependency_order']; graph=projection['complete_import_map']
ck('87 exact module order',len(order)==len(set(order))==87)
for i,module in enumerate(order):ck('dependency order '+module,all(d=='Std' or d in order[:i] for d in graph[module]))
for subject in cfg['sources']:
    data=Path(subject['source_file']).read_bytes(); module=subject['module']
    ck('current subject full bytes '+module,pin(data)==subject['pin']==texts[module]['pin'])
    ck('subject actual imports '+module,re.findall(r'^import (\S+)',data.decode(),re.M)==graph[module])
    ck('exact audit selectors '+module,[p['selector'] for p in api['prints'] if p['module']==module]==subject['prints'])
    ck('no proof escape '+module,re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',data.decode()) is None)
own={x['name']:x for x in api['own']}; called={x['name']:x for x in api['called']}
for name in ['caps_phase11_1764_future','caps_phase11_1764_late_ports']:
    type_text=own[name]['type']
    for token in ['capsB width rows=true','base=0 ∨ base=80 ∨ base=160','4≤width','(base+11)','[1,7,6,4]']:
        ck(name+' same-word premise '+token,token in type_text)
trap=own['twelve_no_low']['full']
for token in ['(base+12)','(base+11)','(base+13)','clock11','advance11','clock12','advance12',' 4 (by decide) hw','lo12 hb12','prev']:
    ck('moving dual argument binding '+token,token in trap)
for token in ['(t-1)','(i-1)','lowCarryAt B','highCarryAt B','highCarryAt C','highDigitAt B','i≤width']:
    ck('complete moving dual contract '+token,token in called['moving_no_dual_trap']['type'])
for name in ['step13_two','step14_five','step15_twelve','step16_five','selected_seven']:
    ck('selected complete scalar lemma '+name,name in own and own[name]['module'].endswith('FutureAlgebra'))
ck('distinct phase13 and phase15 actual inlet bindings','ca.symm' in own['caps_phase11_1764_future']['body'] and 'ea.symm' in own['caps_phase11_1764_future']['body'])
ck('accepted native qualification retained',auth['fail_checks']==0 and auth['accepted_count']==len(accepted)==2)
for row in accepted:
    ck('accepted source/object row '+row['module'],row['authentication']==pin((B/'AUTHENTICATION.json').read_bytes()) and pin(Path(row['path']).read_bytes())==row['object'])
comparison={'schema':'p196-phase11-future-independent-source-comparison-v1','status':'PASS','checks':checks,'pass':len(checks),'fail':0,'compiler_calls':0,'query_calls':0,'finite_predicate_executions':0}
review={'schema':'p196-phase11-future-independent-source-review-v1','status':'CLOSED_NO_SOURCE_CHANGES',
 'reviewer':'/root/runtime_setup','author':'/root/frontier_audit',
 'chronology':'This separate independent source review was completed after the two sole native originals. Complete author source/interface intake preceded those originals under standing authorization; this review is not represented as a pre-invocation gate.',
 'source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':pin((A/'API.json').read_bytes()),'current_sources':[x['pin'] for x in cfg['sources']],
 'scope':cfg['scope'],'original_authentication':pin((B/'AUTHENTICATION.json').read_bytes()),'accepted_rows':pin((B/'ACCEPTED_ORIGINALS.json').read_bytes()),
 'findings':[
  {'topic':'Common word and width','finding':'Both public conclusions retain one capsB value, the same rows and base, and width at least four. The three bases are explicit. No existence claim or temporal row-periodicity premise is introduced.'},
  {'topic':'Moving dual cut','finding':'The trap instantiation uses t=base+12 and i=4. Its A/B/C rows are base+11/base+12/base+13. The B low and high carries are at cut4; the C high carry and B predecessor digit are at cut3. Edge clocks and advance conditions match the called contract.'},
  {'topic':'Previous digit','finding':'The actual fourth entry of Q12 is nine, and the actual high inlet at cut4 is zero. highDigitAt_eq therefore supplies the exact predecessor digit required by the trap, with source length obtained from caps_head_data.'},
  {'topic':'Selected phase13 inlet','finding':'The accepted Carry profile gives Q12=[3,14,12,9] and Q13=[8,8,2]. A zero actual phase13 cut3 inlet contradicts the moving dual trap; its Fin2 bound then selects inlet one.'},
  {'topic':'Separate later carries','finding':'The phase14,15,16 inlets remain separate Fin2 values. The scalar lemmas transport Q14=[17,16,5], Q15=[8,15,12], Q16=[17,11,5+e], Q17=[10,7+e]. The accepted phase17 second-value cover and e at most one force e=0.'},
  {'topic':'Native separation','finding':'The two existing accepted original outcomes are preserved independently. This review performs byte/interface/source checks only and invokes neither Lean nor a finite predicate or query.'}],
 'limitations':['The conclusions remain conditional on the displayed actual entry and width. They do not assert existence of caps rows or a final P196 verdict.'],
 'independent_static_checks':len(checks),'independent_failures':0,'author_static_checks_reused_as_independent':False,'source_changes':0,'native_invocations':0}
OUT.mkdir()
for name,value in [('COMPARISON.json',comparison),('REVIEW.json',review)]:
    data=(json.dumps(value,indent=2)+'\n').encode();(OUT/name).write_bytes(data);assert (OUT/name).read_bytes()==data
print(json.dumps({'review':pin((OUT/'REVIEW.json').read_bytes()),'comparison':pin((OUT/'COMPARISON.json').read_bytes()),'checks':len(checks),'fail':0}))
