"""Read-only DATA review of saved components; never imports or runs Lean/native drivers."""
from pathlib import Path
import ast,gzip,hashlib,json,math,re,sys

def fingerprint(p):
    b=Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def verify(root):
    root=Path(root); records=[]; inventories={}; inverses={}; types={}; dependencies={}
    def ck(name,value): records.append({'name':name,'passed':bool(value)})
    def j(p): return json.loads(p.read_bytes())
    info=j(root/'REVIEW_INPUTS.json')
    expected_limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
    runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
    external={'compiler':runtime/'lean4/bin/lean','checker':runtime/'checker/.lake/build/bin/lean4checker','foundation':Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean')}
    for name,path in external.items(): dependencies[name]={'path':str(path),'binding':fingerprint(path)}
    sources={}
    for k in [25,26]:
        tag='future'+str(k);d=root/'inputs'/tag;mod='SeventeenOneNineNineFuture'+str(k)
        source=d/(mod+'.lean'); audit=d/(mod+'Audit.lean'); obj=d/(mod+'.olean'); gz=d/(mod+'.olean.gz')
        s=source.read_text();a=audit.read_text();sources[k]=s
        v=j(d/'LEAN_VERIFICATION.json');r=j(d/'RESULT_AND_SCOPE.json');f=j(d/'failed_attempt1/LEAN_VERIFICATION.json');enc=j(d/'OBJECT_ENCODING.json')
        script=(d/'verify_three_stages.py').read_text();ast.parse(script)
        inventories[tag]=[{'path':p.relative_to(d).as_posix(),**fingerprint(p)} for p in sorted(d.rglob('*')) if p.is_file()]
        for name,path in [('source',source),('audit',audit),('object',obj)]:
            binding=fingerprint(path)
            ck(tag+'.'+name+'.record',binding==v[name]==r[name])
            ck(tag+'.'+name+'.expected',binding['sha256']==info['components'][str(k)][name+'_sha256'])
        ck(tag+'.status',v['status']==r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
        ck(tag+'.no_global_admission',v['full_project_endpoint_compiled'] is False and v['accepted_global_pool_change']==r['accepted_global_pool_change']==0 and v['P196']==r['P196']=='UNDECIDED')
        ck(tag+'.limits',v['limits']==expected_limits and f['limits']==expected_limits)
        ck(tag+'.foundation_record',v['foundation']==f['foundation']==dependencies['foundation']['binding'])
        for n in ['compiler','checker']: ck(tag+'.runtime.'+n,v['runtime'][n]==f['runtime'][n]==dependencies[n]['binding'])
        imports=re.findall(r'^import (.+)$',s,re.M)
        ck(tag+'.imports',imports==(['P196.Foundations.LychrelDigitSums'] if k==25 else ['SeventeenOneNineNineFuture25']))
        ck(tag+'.audit_import',re.findall(r'^import (.+)$',a,re.M)==[mod])
        ck(tag+'.no_source_escape',not re.search(r'\b(sorry|admit|axiom|unsafe|partial)\b',s) and 'set_option autoImplicit false' in s and 'set_option Elab.async false' in s)
        names=['one_nine_nine_future25_forced_carries'] if k==25 else ['nine_nine_next_filter','one_nine_nine_future26_four_values']
        ck(tag+'.public_names',re.findall(r'^theorem ([A-Za-z0-9_]+)',s,re.M)==names)
        ck(tag+'.axiom_print_names',re.findall(r'^#print axioms (.+)$',s,re.M)==names and re.findall(r'^#print axioms (.+)$',a,re.M)==names)
        audit_starts=[m.end() for m in re.finditer(r'^example',a,re.M)]
        ck(tag+'.audit_examples',len(audit_starts)==len(names))
        types[tag]={}
        old=(d/'failed_attempt1'/(mod+'.lean')).read_text()
        for i,name in enumerate(names):
            pos=s.index('theorem '+name)+len('theorem '+name);ty=s[pos:s.index(' := by',pos)]
            apos=audit_starts[i];aty=a[apos:a.index(' :=\n',apos)]
            opos=old.index('theorem '+name)+len('theorem '+name);oty=old[opos:old.index(' := by',opos)]
            types[tag][name]=ty
            ck(tag+'.literal_type.'+name,ty==aty)
            ck(tag+'.type_preserved.'+name,ty==oty)
        if k==25:
            before='        rw [cl25, Nat.add_zero] at he\n';after='        simp only [cl25, Nat.add_zero] at he\n'
        else:
            before='    simpa only [b25, bl25] using he\n';after='    rw [b25, bl25] at he\n    change C 25 = 0 + (9 + carry B ((L + 1) - 26)) % 10 at he\n    simpa only [Nat.zero_add] using he\n'
        inverses[tag]={'before':before,'after':after,'before_count':old.count(before),'after_count':s.count(after),'whole_forward':old.replace(before,after)==s,'whole_inverse':s.replace(after,before)==old}
        ck(tag+'.unique_whole_inverse',old.count(before)==s.count(after)==1 and inverses[tag]['whole_forward'] and inverses[tag]['whole_inverse'])
        ck(tag+'.audit_unchanged',audit.read_bytes()==(d/'failed_attempt1'/(mod+'Audit.lean')).read_bytes())
        ck(tag+'.driver_unchanged',(d/'verify_three_stages.py').read_bytes()==(d/'failed_attempt1/verify_three_stages.py').read_bytes())
        ck(tag+'.failed_source_binding',fingerprint(d/'failed_attempt1'/(mod+'.lean'))==f['source'])
        ck(tag+'.failed_audit_binding',fingerprint(d/'failed_attempt1'/(mod+'Audit.lean'))==f['audit'])
        fl=(d/'failed_attempt1/compile.log').read_text();fs=f['stages']
        ck(tag+'.failed_attempt_preserved',f['status']=='FAILED' and len(fs)==1 and fs[0]['returncode']==1 and fs[0]['timed_out'] is False and 'sorryAx' in fl)
        ck(tag+'.failed_log_hash',fingerprint(d/'failed_attempt1/compile.log')['sha256']==fs[0]['log_sha256'])
        ck(tag+'.failed_diagnostic',('142:12: error: tactic' in fl and '(C 25 + 0)' in fl) if k==25 else ('123:4: error: type mismatch' in fl and '(9 + 1) % 10' in fl))
        stages=v['stages'];ck(tag+'.three_stages',[x['stage'] for x in stages]==['compile','official_replay','imported_audit'] and r['successful_stages']==stages)
        flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
        expected_commands=[[str(external['compiler']),*flags,'-o',mod+'.olean',mod+'.lean'],[str(external['checker']),mod],[str(external['compiler']),*flags,mod+'Audit.lean']]
        fq=['P196.Research.'+mod+'.'+n for n in names]
        pattern=''.join("'"+re.escape(n)+"' depends on axioms: \\[propext,\\s+Quot\\.sound\\]\\n" for n in fq)
        for i,st in enumerate(stages):
            label=tag+'.'+st['stage'];log=d/st['log'];text=log.read_text()
            ck(label+'.command',st['command']==expected_commands[i])
            ck(label+'.actual_success',type(st['returncode']) is int and st['returncode']==0 and st['timed_out'] is False and 0<st['seconds']<60)
            ck(label+'.log_hash',fingerprint(log)['sha256']==st['log_sha256'])
            ck(label+'.whole_log',text=='' if i==1 else re.fullmatch(pattern,text) is not None)
            ck(label+'.same_object',st['object']==v['object']==fingerprint(obj))
            ck(label+'.foundation_post',st['foundation_sha256_after']==v['foundation']['sha256'])
            if k==26: ck(label+'.dependencies_post',st['dependency_objects_unchanged'] is True)
        ck(tag+'.axioms_exact',v['axioms']==r['axioms']==['Quot.sound','propext'])
        count=r['actual_native_processes'] if k==25 else r['total_process_count']
        seconds=r['total_native_seconds'] if k==25 else r['total_process_seconds']
        ck(tag+'.four_recorded_processes',count==4 and math.isclose(seconds,sum(x['seconds'] for x in stages+fs),abs_tol=1e-9))
        for name,needle in [('affinity','os.sched_setaffinity(0,{cpu})'),('memory',"resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))"),('cpu','resource.setrlimit(resource.RLIMIT_CPU,(60,60))'),('stack',"resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))"),('wall','process.wait(timeout=60)'),('setup','preexec_fn=setup'),('pinned_path',"env['PATH'] = str(runtime/'lean4/bin') + os.pathsep"),('postsource',"binding(root/(module+'.lean'))==report['source']"),('sameobject',"assert binding(obj)==report['object']")]:ck(tag+'.driver_guard.'+name,needle in script)
        compressed=enc['compressed'] if k==25 else enc['gzip']
        ck(tag+'.gzip_binding',fingerprint(gz)==compressed)
        ck(tag+'.object_carrier_roundtrip',enc['object']==v['object'] and gzip.decompress(gz.read_bytes())==obj.read_bytes())
    helper=lambda s:s[s.index('private theorem row_bit'):s.index('\ntheorem ')]
    ck('exact_five_row_helpers_shared',helper(sources[25])==helper(sources[26]))
    ck('future26_calls_same_future25','one_nine_nine_future25_forced_carries q L hq hB\n    (by omega) hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25' in sources[26])
    ck('future25_width26', '(hL : 26 ≤ L)' in types['future25']['one_nine_nine_future25_forced_carries'])
    ck('future26_width27', '(hL : 27 ≤ L)' in types['future26']['one_nine_nine_future26_four_values'])
    ck('future25_cuts_exact',types['future25']['one_nine_nine_future25_forced_carries'].endswith('carry q (L - 25) = 1 ∧ carry q (L - 26) = 1'))
    ck('future26_values_exact',types['future26']['one_nine_nine_future26_four_values'].endswith('q 26 = 9 ∨ q 26 = 14 ∨ q 26 = 15 ∨ q 26 = 16'))
    failed=[x for x in records if not x['passed']]
    return {'schema':1,'status':'PASS_INDEPENDENT_SAVED_COMPONENT_DATA_REVIEW' if not failed else 'FAIL','checks':records,'check_count':len(records),'failed':failed,'complete_input_bindings':inventories,'exact_failed_source_inverses':inverses,'complete_public_and_literal_types':types,'current_dependency_observations':dependencies,'native_executions_by_reviewer':0,'driver_executions_by_reviewer':0,'old_suite_reruns':0,'provider_requests':0,'accepted_global_pool_change':0}

if __name__=='__main__':
    r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':r['status'],'checks':r['check_count'],'failed':r['failed']}));sys.exit(0 if not r['failed'] else 1)
