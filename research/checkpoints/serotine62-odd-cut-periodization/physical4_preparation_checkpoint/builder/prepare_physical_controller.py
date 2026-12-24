from pathlib import Path
import json,re,hashlib,ast
root=Path('/workspace/scratch/6c01021eb5e1');packet=root/'physical_visible_return_hosted'
source=(packet/'reference/visible_controller.py').read_text()
assert hashlib.sha256(source.encode()).hexdigest()=='1517ae5e31a1386f1db11d6b7bd259db992b5ced661139622ef73b11e8b61dde'
def method(s,name):
 a=s.index('    def '+name+'(');b=s.find('\n    def ',a+1);c=s.find('\ndef main(',a+1)
 if b<0 or (c>=0 and c<b):b=c
 return s[a:b]
def change_method(s,name,fn):
 old=method(s,name);return s.replace(old,fn(old),1)
def one(s,a,b):
 assert s.count(a)==1,(a,s.count(a));return s.replace(a,b,1)
target_data=[
 ('PhysicalThreeTailStep',8171,'7919fa847b2017c5e5053f685127bc9049df20c05e8f6993c494e0a0f92783fc','832ad1e2bb2e0b21347c69707872425bcae55ffc7a9550669aa2f0a911e1bbd4','fields_three_tail_step','PhysicalThreeTailStep.independent_review.json','a91663051d66332bb9edbe30b420e800c9b273813b8b9b7c3e886579868ce179'),
 ('PhysicalThreeVisibleReturnCore',4756,'21c2bf48a3e3e067e743f7494415322f02eea6a518f4fa2d7dd6102accca755b','9d5530642b085cacd3211ef2545268f9863b692021427f5d7a56e631b07ecd45','fields_three_visible_return_in_saved_core','PhysicalThreeVisibleReturnCore.independent_review.json','02a1deadf122f9f98e727e1119625549f90e5e46dc8e61402fafeda8f8fdbe38'),
 ('PhysicalFourVisibleReturnCore',3239,'11fb053637d15d6ea9c96085b509b7bc59dda1e5d66f95fb3d75f3ab5259bff5','d6bb00b10a56266399020287fcd3417513ceb4e5f79bbbfff6fde873ff2e21ae','fields_four_visible_return_in_saved_core','PhysicalFourVisibleReturnCore.independent_review.json','d733ee822d5a66db923b75418047b6daeb2e53307de3d400fbcd2bbbec7a2305'),
 ('StationaryThreeReturnControl',1539,'bb7aab106b7c5b15ad665cfe7f403a1a060af928378548d1ad3faa5ecdfa169a','fd78a82e0c5a7091150ec65ee98fc22e6fc514dccff2002dac71b7cf9753679e','three_return_without_quotient_return','StationaryThreeReturnControl.source_review.json','c63587a4000867ac672a57743c2a39e4faec8f814be523e206b27399b1b4ffb4')]
modules=['P196.UniformSixRelaxationProbe.'+x[0] for x in target_data]
endpoints={m:['UniformSixRelaxationProbe.'+x[0]+'.'+x[4]] for m,x in zip(modules,target_data)}
applications={m:es for m,es in endpoints.items()}
applications[modules[1]]=['PhysicalThreeVisibleReturnCore.fields_three_visible_return_in_saved_core']
constants='MODULES = '+repr(modules)+'\nSOURCE_PINS = '+repr({m:(x[1],x[2]) for m,x in zip(modules,target_data)})+'\nENDPOINTS = '+repr(endpoints)+'\nAUDIT_PINS = '+repr({m:x[3] for m,x in zip(modules,target_data)})+'\nTYPE_REVIEW_PINS = '+repr({m:['source_reviews/'+x[5],x[6]] for m,x in zip(modules,target_data)})+'\nAPPLICATION_REFERENCES = '+repr(applications)+'\n'
a=source.index('MODULES =');b=source.index('PERIODIC_ENDPOINTS =')
source=source[:a]+constants+source[b:]
source=source.replace('ClockVisibleCycleGate','PhysicalVisibleReturnGate')
source=one(source,'"""Held absolute-start visible-cycle consumer; exact346 required inputs; no old proof actions."""','"""Held four physical/return-control consumers; exact369 required inputs; no old proof actions."""')
def preflight(s):
 s=one(s,'p196-r62-stationary-clock-visible-cycle-gate-v1','p196-r62-physical-visible-return-four-gate-v1')
 s=one(s,"self.p['module_count']==1 and self.p['endpoint_count']==1","self.p['module_count']==4 and self.p['endpoint_count']==4")
 s=one(s,'one absolute-start target and one endpoint','four ordered targets and four endpoints')
 s=s.replace('346','369').replace('347','373')
 s=one(s,"['COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1']","['COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1']")
 s=one(s,"{'COHERENT128':87,'RANK_OLD55':55,'RANK_NEW199':199,'TAILBRIDGE1':1,'WORDS_ACCEPTED2':2,'PERIODIC_SEGMENT_ACCEPTED1':1,'CLOCK_COMPLEMENT_INPUT1':1}","{'COHERENT128':109,'RANK_OLD55':55,'RANK_NEW199':199,'TAILBRIDGE1':1,'WORDS_ACCEPTED2':2,'PERIODIC_SEGMENT_ACCEPTED1':1,'CLOCK_COMPLEMENT_INPUT1':1,'CLOCK_ABSOLUTE_INPUT1':1}")
 s=one(s,"{'COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1'}","{'COHERENT128','RANK_OLD55','RANK_NEW199','TAILBRIDGE1','WORDS_ACCEPTED2','PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1'}")
 s=one(s,"require(all(':=' in a['declaration'] and a['declaration'].count(a['endpoint'])==1 for a in spec['assertions']),\n                    'each independently reviewed assertion directly names its endpoint')","require([a['application_reference'] for a in spec['assertions']]==APPLICATION_REFERENCES[m] and\n                    all(':=' in a['declaration'] and\n                        a['application_reference'] in {a['endpoint'],a['endpoint'].removeprefix('UniformSixRelaxationProbe.')} and\n                        a['declaration'].count(a['application_reference'])==1 for a in spec['assertions']),\n                    'each exact independently reviewed assertion names its canonical endpoint reference')")
 s=s.replace('Exact accepted StationaryClockComplement object and original receipt are still unresolved; no retrieval or native work','Exact accepted Complement and Absolute objects or original receipts are still unresolved; no retrieval or native work')
 s=s.replace('recorded_accepted_context_pairs=395','recorded_accepted_context_pairs=396').replace('unused_context_pairs_not_materialized=49','unused_context_pairs_not_materialized=27').replace('requested_endpoint_count=1','requested_endpoint_count=4').replace('imported_full_type_assertions_requested=1','imported_full_type_assertions_requested=4')
 return s
source=change_method(source,'preflight',preflight)
def extra(s):
 s=s.replace("self.frozen_json('extra_input_bindings.json')","self.frozen_json('pending_input_bindings.json')").replace('p196-r62-visible-cycle-extra-input-bindings-v1','p196-r62-physical-visible-extra-input-bindings-v1')
 a=s.index("        require(len(self.context_rows)==395, '393 accepted-context names plus exactly two required inputs')")
 s=s[:a]+"""        absolute=bindings['absolute_visible_cycle']
        module='P196.UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute'
        require(absolute['module']==module and module not in self.context_rows and
                (absolute['source_bytes'],absolute['source_sha256'])==(7372,'05c059925d1d6adf9a8b74e0678f9017f3afaa7d98842d847aa2fb0994a21bc5') and
                absolute['source_git_blob']=='309b3ed05fa067cdad5d48488a73b0d5739095bc',
                'exact separately reviewed Absolute source; no accepted object inferred')
        b=self.packet_file(absolute['source_file']).read_bytes()
        require(len(b)==absolute['source_bytes'] and digest(b)==absolute['source_sha256'] and
                hashlib.sha1(b'blob '+str(len(b)).encode()+b'\\0'+b).hexdigest()==absolute['source_git_blob'] and
                imports(b.decode())==absolute['imports'], 'actual pending Absolute source and imports')
        if absolute['accepted_transport'] is None:
            require(all(absolute[k] is None for k in ['observed_current_run','artifact','object','master_receipt','module_receipt']) and
                    bindings['accepted_absolute_endpoints_claimed']==0, 'unresolved Absolute producer/object/receipt slots remain null')
            self.pending_extra_modules.append(module)
            self.context_rows[module]={'module':module,'group':'CLOCK_ABSOLUTE_INPUT1','imports':absolute['imports'],
                'lean':{'member':'sources/'+module.replace('.','/')+'.lean','bytes':absolute['source_bytes'],'sha256':absolute['source_sha256']},
                'olean':None,'acceptance':None,'status':'PENDING_ACTUAL_ACCEPTANCE'}
        else:
            require(all(absolute[k] is not None for k in ['observed_current_run','artifact','object','master_receipt','module_receipt']),
                    'all genuine Absolute producer/object/receipt bindings are required together')
            spec=absolute['accepted_transport']
            require(isinstance(spec,dict) and set(spec)=={'file','sha256'} and
                    file_sha(self.packet_file(spec['file']))==spec['sha256'], 'frozen actual Absolute transport')
            transport=self.frozen_json(spec['file']);observed=absolute['observed_current_run']
            require(isinstance(observed['run_id'],int) and observed['run_id']>0 and
                    re.fullmatch('[0-9a-f]{40}',observed['source_commit']) is not None and
                    transport['expected_original']['run_id']==observed['run_id'] and
                    transport['expected_original']['source_commit']==observed['source_commit'] and
                    transport['expected_original']['run_attempt']==1 and
                    transport['artifact']==absolute['artifact'] and transport['files']['object']==absolute['object'] and
                    transport['files']['master']==absolute['master_receipt'] and
                    transport['files']['module_receipt']==absolute['module_receipt'],
                    'actual Absolute producer, artifact and raw receipt bindings')
            row=self.validate_original_module_receipt(transport,
                (absolute['source_bytes'],absolute['source_sha256']),
                ['UniformSixRelaxationProbe.StationaryClockVisibleCycleCoreAbsolute.three_visible_return_in_saved_core'],True)
            require(row['module']==module and row['imports']==absolute['imports'] and
                    row['group']=='CLOCK_ABSOLUTE_INPUT1' and bindings['accepted_absolute_endpoints_claimed']==1,
                    'reuse only the actually accepted one-endpoint Absolute prerequisite')
            self.context_rows[module]=row
        require(len(self.context_rows)==396, '393 accepted-context names plus exactly three required inputs')
        require(self.p['required_dependency_pairs']==369 and
                self.p['accepted_dependency_pairs']==369-len(self.pending_extra_modules) and
                self.p['pending_accepted_dependency_pairs']==len(self.pending_extra_modules) and
                self.p['accepted_extended_context_pairs']==396-len(self.pending_extra_modules),
                'accepted counts exclude both unresolved prerequisite receipts')
        self.report.update(recorded_source_context_pairs=396,recorded_accepted_context_pairs=396-len(self.pending_extra_modules),
                           pending_accepted_input_receipts=self.pending_extra_modules)
"""
 return s
source=change_method(source,'prepare_extra_input_rows',extra)
def release(s):
 s=s.replace('recorded exact1/1 release','recorded exact4/4 release').replace('serotine62-stationary-clock-visible-cycle.yml','serotine62-physical-visible-return.yml')
 s=one(s,"{'workflow_file':self.p['workflow_file'],'target_module':MODULES[0]}","{'workflow_file':self.p['workflow_file'],'target_modules':MODULES}")
 s=s.replace('prior-run guard belongs only to this exact new module workflow','prior-run guard belongs only to this exact four-module workflow')
 return s
source=change_method(source,'release_and_dedup',release)
def restore(s):
 s=s.replace('len(selected)==174','len(selected)==218').replace('exact87 of original128','exact109 of original128').replace('len(self.source_map)==87','len(self.source_map)==109').replace('len(self.archive_members)==174','len(self.archive_members)==218').replace('exactly87 pairs','exactly109 pairs').replace("self.report['restored_dependency_pairs']=87","self.report['restored_dependency_pairs']=109")
 s=s.replace("'PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1'}","'PERIODIC_SEGMENT_ACCEPTED1','CLOCK_COMPLEMENT_INPUT1','CLOCK_ABSOLUTE_INPUT1'}")
 s=s.replace('==346','==369').replace('==692','==738').replace('all346','all369').replace('verified_dependency_pairs=346','verified_dependency_pairs=369').replace('complete_source_closure_count=347','complete_source_closure_count=373')
 return s
source=change_method(source,'restore_accepted_dependencies',restore)
def verify(s):
 return s.replace('346','369').replace('sole absolute-start visible-cycle target independently completed','all four physical and return-control targets independently completed').replace('ABSOLUTE_VISIBLE_CYCLE_ONE_ENDPOINT_PASSED','PHYSICAL_VISIBLE_RETURN_FOUR_ENDPOINTS_PASSED').replace('accepted_endpoint_count=1','accepted_endpoint_count=4').replace('imported_full_type_assertions_verified=1','imported_full_type_assertions_verified=4')
source=change_method(source,'verify_targets',verify)
ast.parse(source)
(packet/'controller.py').write_text(source)
(root/'work/physical_four_target_constants.json').write_text(json.dumps({'target_data':target_data,'modules':modules,'endpoints':endpoints,'application_references':applications},indent=2)+'\n')
print(json.dumps({'controller_bytes':len(source.encode()),'controller_sha256':hashlib.sha256(source.encode()).hexdigest(),'new_module_count':len(modules),'required_dependencies':369,'native_engine_unchanged':True,'native_calls':0}))
