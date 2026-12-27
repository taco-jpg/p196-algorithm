const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const ROOT=process.cwd(), DIR=path.join(ROOT,'second8_eleven_one_ten_preimages'), OUT=path.join(DIR,'author_packet');
const read=p=>fs.readFileSync(path.join(ROOT,p),'utf8'), parse=p=>JSON.parse(read(p)), J=x=>JSON.stringify(x,null,2)+'\n';
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const ident=s=>{let b=Buffer.from(s);return {bytes:b.length,sha256:sha(b),git_blob_computed:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};};
const checks=[];function check(name,ok,detail){checks.push({name,ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
function declaration(s,name,kind='header'){
 const re=new RegExp('^(?:private )?(?:theorem|def|abbrev)\\s+'+name+'\\b','m'),m=re.exec(s);
 if(!m)throw Error('Missing declaration '+name);const start=m.index;
 if(kind==='header'&&/^(?:private )?theorem\b/.test(m[0])){const end=s.indexOf(':=',start);if(end<0)throw Error('No header end');return s.slice(start,end+2);}
 const after=s.slice(start),next=/\n(?=(?:\/--|\/-!|(?:private )?(?:theorem|def|abbrev)\s|macro\s|namespace\s|end\s|#print\s))/.exec(after);
 return (next?after.slice(0,next.index):after).trimEnd();
}
const mod='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages',name=mod.split('.').pop()+'.lean',source=read('second8_eleven_one_ten_preimages/'+name);
check('selected4e570 source',sha(source)==='4e5706a4083ad4b5fe6604bf5e644d10c7e030f0087aeef99520d274472d3f4c');
const E=parse('second8_eleven_one_sixteen_preimages/COMPLETE_AUTHOR_MAP.json').files,T=parse('second8_eleven_one_ten/COMPLETE_AUTHOR_MAP.json').files;
const files={[name]:source},bank={};
for(const P of [E,T])for(const [m,x] of Object.entries(JSON.parse(P['full_project_sources.json']))){if(bank[m])check('shared supplier literal '+m,bank[m].text===x.text);else bank[m]=x;}
const tm='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTen',em='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages';
for(const [m,P] of [[tm,T],[em,E]]){let s=P[m.split('.').pop()+'.lean'];bank[m]={module:m,text:s,...ident(s)};}
check('corrected c484 generic supplier',bank[em].sha256==='c484c00545c6591c09b3c1f43354f9586dd7277416c1653edb5a6fbc9d5d3b02');
const contracts=[],contractKeys=new Set();
for(const P of [E,T])for(const c of JSON.parse(P['project_contracts.json'])){let k=c.module+'#'+c.name;if(!contractKeys.has(k)){contractKeys.add(k);contracts.push(c);}}
const extra=['TenRows','tenPhase50Tail','tenPhase52Tail','ElevenOneTenTrace','ElevenOneTenJoinedTrace','returning_phase43_seven_eight_eleven_one_ten','returning_phase12_two_second9_seven_eight_eleven_one_ten','tenPhase46Tail','phase46_ten_complete_factor','ten_phase46_tail_head_upper','sixPhase46Tail','phase46_six_complete_factor','six_phase46_tail_head_lower'];
for(const n of extra){
 const hits=Object.entries(bank).filter(([m,x])=>new RegExp('^(?:private )?(?:theorem|def|abbrev)\\s+'+n+'\\b','m').test(x.text));
 check('unique consumed declaration '+n,hits.length===1);
 const [m,x]=hits[0],kind=/^(?:private )?theorem\b/.test(declaration(x.text,n,'full'))?'theorem':'definition';
 const c=declaration(x.text,n,kind==='theorem'?'header':'full').replace(/\s*:=\s*$/,'');
 contracts.push({module:m,name:n,kind,contract:c,contract_sha256:sha(c),source:ident(x.text),source_offset:x.text.indexOf(c),full_source_locator:'full_project_sources.json#/'+m,scope:'Consumed exact complete type/definition. Supplier proof is reused; source review is not native acceptance.'});contractKeys.add(m+'#'+n);
}
for(const c of contracts){const s=bank[c.module]?.text;check('exact complete API '+c.module+'#'+c.name,!!s&&s.includes(c.contract));check('API text commitment '+c.name,sha(c.contract)===c.contract_sha256);}
for(const [m,x] of Object.entries(bank)){check('complete supplier binding '+m,x.bytes===Buffer.byteLength(x.text)&&x.sha256===sha(x.text));}
files['project_contracts.json']=J(contracts);files['full_project_sources.json']=J(bank);
const standardSources={};for(const P of [E,T])for(const [p,s] of Object.entries(P))if(p.endsWith('.lean')&&p.startsWith('standard'))standardSources[sha(s)]=s;
const div=read('second6_zero_terminal/author_packet/standard/Init/Data/Nat/Div/Basic.lean');standardSources[sha(div)]=div;
const std=new Map();for(const P of [E,T])for(const x of JSON.parse(P['standard_contracts.json'])){const k=x.qualified_name||x.name;if(std.has(k))check('same Standard contract '+k,std.get(k).text===x.text);else std.set(k,{...x});}
function standardDecl(s,n){
 const m=new RegExp('^(?:@\\[[^\\n]+\\]\\s*)?(?:protected )?theorem\\s+'+n+'\\b','m').exec(s);if(!m)throw Error(n);
 const after=s.slice(m.index);const next=/\n(?=(?:\/--|@\[[^\n]+\]\s*(?:protected )?(?:theorem|def)|(?:protected )?(?:theorem|def)\s|end\s))/.exec(after);
 return (next?after.slice(0,next.index):after).trimEnd();
}
for(const n of ['mod_lt','mod_eq_of_lt']){const text=standardDecl(div,n);std.set('Nat.'+n,{qualified_name:'Nat.'+n,namespace:'Nat',name:n,text,...ident(text),full_source_sha256:sha(div),full_source_git_computed:ident(div).git_blob_computed,route:'Retained complete Lean4.19.0 Init/Data/Nat/Div/Basic.lean from second6_zero_terminal packet'});}
for(const [k,x] of std){const s=standardSources[x.full_source_sha256];check('complete Standard supplier '+k,!!s&&s.includes(x.text));x.full_source_path='standard_sources/'+sha(s)+'.lean';delete x.full_source_local_path;files[x.full_source_path]=s;}
files['standard_contracts.json']=J([...std.values()]);
files['macro_contracts.json']=E['macro_contracts.json'];
files['generated_constructor_contracts.json']=T['generated_constructor_contracts.json'];
const macros=JSON.parse(files['macro_contracts.json']);for(const m of macros){check('pure inherited macro '+m.name,bank[m.defining_module].text.includes(m.complete_macro));check('exact inherited macro target '+m.name,bank[m.target_module].text.includes(m.complete_target_body));}
const parents=parse('second8_eleven_one_ten_preimages/physical_parent_preservation.json');for(const p of parents){check('whole old physical header '+p.parent,declaration(bank[tm].text,p.parent,'header')===p.parent_header);check('literal whole parent first return '+p.parent,declaration(source,p.new_name,'header').includes('('+p.parent_return+') ∧'));check('whole parent returned by body '+p.parent,declaration(source,p.new_name,'full').includes('refine ⟨hKeep,?_⟩'));}
files['physical_parent_preservation.json']=J(parents);
const declarations=[...source.matchAll(/^(?:private )?(theorem|def|abbrev)\s+([A-Za-z0-9_]+)/gm)].map(m=>({name:m[2],kind:m[1],text:declaration(source,m[2],'full')}));
const bodies=declarations.filter(x=>x.kind==='theorem'),audits=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);check('eleven complete proof bodies',bodies.length===11);check('eight exact audit endpoints',audits.length===8);check('four complete definitions',declarations.length-bodies.length===4);
const stripped=source.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');check('no proof bypass',!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(stripped));check('options retained',source.includes('set_option autoImplicit false')&&source.includes('set_option maxHeartbeats 4000000'));
const capSource=read('phase48_target10_scalar_suggestion/Phase48TargetTenScalar.lean');for(const n of ['phase48_target_ten_source_head','phase48_target_ten_aligned_preimages'])check('literal Cap-authored scalar '+n,declaration(source,n,'full')===declaration(capSource,n,'full'));
files['scalar_suggestion/Phase48TargetTenScalar.lean']=capSource;
files['complete_declarations.json']=J(declarations.map(x=>({...x,...ident(x.text)})));
const findings={
phase48_target_ten_source_head:'The true d/10 equation at d8/17 and actual s<=18,t<=1 gives s2/11. The quotient and remainder cases retain the same variables.',
phase48_target_ten_aligned_preimages:'Coupling the same aligned head and reverse quotient gives d8/r1 with l11/q0/s2 or l15/q1/s11; d17/r0 with l1/q0/s2 or l5/q1/s11.',
ten_phase48_eight_source_lower:'Projects l>=11 from the exact d8/r1 rows.',
phase48_ten_aligned_source_rows:'Uses nonempty bounded L,U, the same U=aligned L0 1, true d/10 inlet and terminal4 map. Actual reverse-head and tail-bound APIs produce the correlated scalar rows; both whole maps remain.',
phase46_ten_phase48_ten_impossible:'The complete A.head10 phase46 residual identifies the same L below10. The terminal4 target10 pullback puts that same L at least11. Empty following B is retained through the generic factor.',
ten_phase48_seventeen_source_upper:'Projects l<=5 from the exact d17/r0 rows.',
phase46_six_phase48_ten_impossible:'The complete A.head6 phase46 factor gives L.head>=6, while the same complete phase48 target10 gives L.head<=5.',
ten_phase46_rows_exclusions:'Both remaining correlated rows have o10 or17, hence o differs from13 and15.',
eleven_one_ten_preimage_sources:'Retains the full ElevenOneTenJoinedTrace and full earlier/four-row producer. Actual Q48 identifies the same D=d::U; actual Q49 supplies the same terminal4 target10. A nonempty protects the Q46 terminal14 append when reading its head. Only actual fourth13/15 are contradicted; complete10/17 rows remain.',
returning_phase43_seven_eight_eleven_one_ten_preimages:'Retains the literal complete37ac physical parent first, on the same Q and hypotheses, then attaches the full preimage producer under the old actual t10 conditional.',
returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages:'Retains the literal complete37ac original-cut parent, including P,Q12=P++[2],Q33 second9, and attaches the same conditional full producer.'
};
files['body_findings.json']=J(bodies.map(x=>({name:x.name,body:ident(x.text),finding:findings[x.name],status:'AUTHOR_ARGUMENT_SOURCE_ONLY_NATIVE_PENDING'})));
for(const x of bodies)check('body explanation '+x.name,typeof findings[x.name]==='string');
const adopted=[];
for(const [label,dir,expect,count] of [['parent37_cap242','second8_eleven_one_ten_cap_peer','37ac4171196e78e96283e7c5c48962a8c469aa1868caf7f3c0972a30f259d3d9',242],['genericc484_cap569','second8_eleven_one_sixteen_preimages_cap_peer','c484c00545c6591c09b3c1f43354f9586dd7277416c1653edb5a6fbc9d5d3b02',569]]){
 const mt=read(dir+'/COMPLETE_PEER_MAP.json'),pm=JSON.parse(mt),rt=read(dir+'/review.json'),report=JSON.parse(rt),bt=read(dir+'/LOCAL_BINDING.json');
 check('prior exact reviewed source '+label,report.subject.sha256===expect);check('prior complete peer success '+label,report.validation.independent_checks===count&&report.validation.failed===0);
 let checked=0;for(const [p,s] of Object.entries(pm.files)){check('prior peer literal file '+label+'/'+p,read(dir+'/'+p)===s);checked++;}
 const pr='adopted_peers/'+label+'/';files[pr+'review.json']=rt;files[pr+'LOCAL_BINDING.json']=bt;files[pr+'COMPLETE_PEER_MAP.json']=mt;
 adopted.push({label,subject:report.subject,report:ident(rt),map:ident(mt),binding:ident(bt),complete_peer_files:checked,reviewed_check_count:count,proofs_replayed:false,old_validators_rerun:false});
}
files['authority/complete_parent_peer_adoption.json']=J(adopted);
const core=parse('native633_original_intake/core645.json');
files['supplier_bindings.json']=J(Object.entries(bank).map(([m,x])=>({module:m,...ident(x.text),accepted_ordinal:(()=>{const i=core.pairs.findIndex(p=>p.module===m&&p.source_sha256===x.sha256);return i<0?null:i+1;})(),new_acceptance_claim:false})));
files['source_identity.json']=J({module:mod,...ident(source),bodies:11,audits:8,definitions:4,status:'SOURCE_ONLY_UNCOMPILED'});
files['ATTRIBUTION.json']=J({schema:'ffba-t10-preimage-attribution-v2',scalar_suggestion:{author:'left_cap_formalization',source:ident(capSource),declarations:['phase48_target_ten_source_head','phase48_target_ten_aligned_preimages'],status:'Unchanged complete theorem texts; independent peer must be Tail, not scalar author Cap.'},generic_factors:{author:'environment_recovery',module:em,source:ident(bank[em].text),used:['phase46_ten_complete_factor','ten_phase46_tail_head_upper'],complete_peer:'Cap569',native_status:'PENDING'},shared_six_factors:{module:'P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNinePhaseFortySix',used:['phase46_six_complete_factor','six_phase46_tail_head_lower'],status:'Complete prior peer adopted transitively; not reproved.'},new_join_author:'root',scope:'Complete phase48 aligned rows, both same-L contradictions, actual Q45 fourth13/15 exclusions, both literal physical parents.'});
for(const p of ['SOURCE_IDENTITY.json','ATTRIBUTION.json','new_body.lean.txt','six_exclusion.lean.txt','history/source646d.lean.txt'])files['history/preseal/'+p]=fs.existsSync(path.join(OUT,'history/preseal/'+p))?fs.readFileSync(path.join(OUT,'history/preseal/'+p),'utf8'):read('second8_eleven_one_ten_preimages/'+p);
files['actual_carry_substitution.json']=J({scalar_variables:{d:'Same actual D.head from D=d::U',l:'L.headD0',q:'exitCarry L.tail.reverse1',s:'U.headD0',t:'exitCarry U.tail.reverse0',r:'exitCarry L.reverse1'},alignment:'U=aligned L0 1',whole_target:'eightElevenPhase48Tail d U=(10::T)++[4]',true_low_inlet:'d/10',reflected_inlet:0,retained_terminal:4,excluded_actual_fourth:[13,15],remaining_row_order:['Q45 fourth','Q45 following reverse1','Q46 third','Q47 third','Q47 following reverse1','Q48 third'],remaining_rows:[[10,1,1,3,1,8],[17,1,15,8,0,17]],whole_t10_exclusion:false});
files['mathematical_statement.md']='# Actual t10 phase46/phase48 preimages\n\nStatus: complete Lean source, native compilation pending. From the entire ElevenOneTenJoinedTrace on the same Q, the actual Q45 fourth coefficient is neither13 nor15. The two exact remaining correlated rows are (10,1,1,3,1,8) and(17,1,15,8,0,17) in the documented actual-coordinate order. Both full physical parents remain literal first conjuncts.\n\nThe actual terminal4 target10 equation couples the aligned source and reflected carry. For d8/r1 the same source L has head11 or15; for d17/r0 it has head1 or5. The full phase46 residual at A.head10 has L.head<=10, while A.head6 has L.head>=6. These contradict only the actual fourth15 and13 rows respectively. The residual suffix may be empty at the generic factor boundary; the actual L/U used by padded_head are proved nonempty from the full maps.\n\nThe two Cap-authored scalar suggestions are copied literally and attributed; Tail supplies the independent consumer peer. Env c484 supplies the generic ten factor and upper bound through full Cap569 authority. No first228 witness, whole t10 exclusion, performance claim, or native acceptance is implied.\n';
files['status.json']=J({schema:'p196-t10-preimages-source/v1',module:mod,status:'SOURCE_ONLY_PENDING_INDEPENDENT_TAIL_PEER_AND_NATIVE',source:ident(source),source_bodies:11,public_audits:audits,project_contracts:contracts.length,complete_suppliers:Object.keys(bank).length,standards:std.size,pure_aliases:macros.length,accepted_authority:645,canonical_main_integration:false,subject_execution:false,proof_replays:0,open_mathematical_scope:'Actual fourth10/17 remain; no whole t10 or P196 resolution.'});
files['validation/author_checks.json']=J({status:'PASS',checks,proof_or_validator_replays:0});
files['validation/prepare_author_packet.cjs']=fs.readFileSync(__filename,'utf8');
fs.mkdirSync(OUT,{recursive:true});for(const [p,s] of Object.entries(files)){const q=path.join(OUT,p);fs.mkdirSync(path.dirname(q),{recursive:true});fs.writeFileSync(q,s);}
const manifest={schema:'p196-t10-preimages-author-manifest/v1',files:Object.fromEntries(Object.entries(files).map(([p,s])=>[p,ident(s)]))};files['MANIFEST.json']=J(manifest);fs.writeFileSync(path.join(OUT,'MANIFEST.json'),files['MANIFEST.json']);
const binding={schema:'p196-t10-preimages-author-binding/v1',module:mod,source:ident(source),status:'SOURCE_ONLY_UNCOMPILED',files:Object.fromEntries(Object.entries(files).map(([p,s])=>[p,ident(s)])),file_count:Object.keys(files).length,file_bytes:Object.values(files).reduce((s,x)=>s+Buffer.byteLength(x),0),independent_peer:'PENDING_TAIL',native:false};
const bt=J(binding),mt=J({schema:'p196-t10-preimages-complete-author-map/v1',module:mod,status:binding.status,files,local_binding:binding,local_binding_text:bt,local_binding_identity:ident(bt)});
fs.writeFileSync(path.join(DIR,'LOCAL_BINDING.json'),bt);fs.writeFileSync(path.join(DIR,'COMPLETE_AUTHOR_MAP.json'),mt);
for(const [p,s] of Object.entries(files))if(fs.readFileSync(path.join(OUT,p),'utf8')!==s)throw Error('fresh readback '+p);
fs.writeFileSync(path.join(DIR,'SOURCE_IDENTITY.json'),files['source_identity.json']);fs.writeFileSync(path.join(DIR,'ATTRIBUTION.json'),files['ATTRIBUTION.json']);
console.log(J({status:'PASS',source:ident(source),map:ident(mt),binding:ident(bt),files:binding.file_count,file_bytes:binding.file_bytes,checks:checks.length,project_contracts:contracts.length,suppliers:Object.keys(bank).length,standards:std.size,macros:macros.length}));
