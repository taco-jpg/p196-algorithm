const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const ROOT=process.cwd(), DIR=path.join(ROOT,'second8_eleven_one_ten_ten'), OUT=path.join(DIR,'author_packet');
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

const mod='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenTen',name=mod.split('.').pop()+'.lean',source=read('second8_eleven_one_ten_ten/'+name);
check('selected complete source',sha(source)==='812324faa55eceaf1b1f0f91b06bfbe2d121bb34e784d14913d5c91da9fc3a3b');
const P=parse('second8_eleven_one_ten_preimages/COMPLETE_AUTHOR_MAP.json').files;
const files={[name]:source},bank=JSON.parse(P['full_project_sources.json']);
const pm='P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages';
bank[pm]={module:pm,text:P[pm.split('.').pop()+'.lean'],...ident(P[pm.split('.').pop()+'.lean'])};
for(const n of ['DomainCertificate','DomainData']){const m='P196.UniformCapLeftTailDynamics.'+n,s=read('root106_domain_lookup/'+n+'.lean');bank[m]={module:m,text:s,...ident(s)};}
const core=parse('native634_original_intake/core648.json');
for(const n of ['DomainCertificate','DomainData']){const m='P196.UniformCapLeftTailDynamics.'+n,x=bank[m];check('exact accepted domain '+n,core.pairs.some(p=>p.module===m&&p.source_sha256===x.sha256));}
const contracts=JSON.parse(P['project_contracts.json']),keys=new Set(contracts.map(c=>c.module+'#'+c.name));
for(const [m,x] of Object.entries(bank))for(const d of x.text.matchAll(/^(?:private )?(theorem|def|abbrev)\s+([A-Za-z0-9_]+)/gm)){
 const n=d[2],k=m+'#'+n;
 if(keys.has(k)||!(new RegExp('\\b'+n+'\\b')).test(source)&&!m.endsWith('DomainData'))continue;
 const c=declaration(x.text,n,d[1]==='theorem'?'header':'full').replace(/\s*:=\s*$/,'');
 contracts.push({module:m,name:n,kind:d[1]==='theorem'?'theorem':'definition',contract:c,contract_sha256:sha(c),source:ident(x.text),source_offset:x.text.indexOf(c),full_source_locator:'full_project_sources.json#/'+m,scope:'Exact complete supplier statement or definition; imported proof reused without replay.'});keys.add(k);
}
for(const c of contracts){check('full exact API '+c.module+'#'+c.name,bank[c.module].text.includes(c.contract));check('API commitment '+c.name,sha(c.contract)===c.contract_sha256);}
for(const [m,x] of Object.entries(bank))check('full supplier '+m,x.bytes===Buffer.byteLength(x.text)&&x.sha256===sha(x.text));
files['project_contracts.json']=J(contracts);files['full_project_sources.json']=J(bank);
const std=JSON.parse(P['standard_contracts.json']);
for(const [p,s] of Object.entries(P))if(p.startsWith('standard_sources/'))files[p]=s;
function stdDecl(s,n){const m=new RegExp('^(?:@\\[[^\\n]+\\]\\s*)?(?:protected )?theorem\\s+'+n+'\\b','m').exec(s);if(!m)throw Error(n);const a=s.slice(m.index),next=/\n(?=(?:\/--|@\[[^\n]+\]\s*(?:protected )?(?:theorem|def)|(?:protected )?(?:theorem|def)\s|end\s))/.exec(a);return(next?a.slice(0,next.index):a).trimEnd();}
for(const [q,n] of [['List.mem_cons','mem_cons'],['List.mem_singleton','mem_singleton'],['Nat.one_ne_zero','one_ne_zero']]){
 if(std.some(x=>(x.qualified_name||x.name)===q))continue;
 const hits=Object.entries(files).filter(([p,s])=>p.startsWith('standard_sources/')&&new RegExp('^(?:@\\[[^\\n]+\\]\\s*)?(?:protected )?theorem\\s+'+n+'\\b','m').test(s));check('unique Standard source '+q,hits.length===1);
 const [p,s]=hits[0],text=stdDecl(s,n);std.push({qualified_name:q,name:n,text,...ident(text),full_source_sha256:sha(s),full_source_git_computed:ident(s).git_blob_computed,full_source_path:p,route:'Literal complete Lean4.19 source inherited from full4e570 packet'});
}
for(const x of std){const s=files[x.full_source_path];check('complete Standard API '+(x.qualified_name||x.name),!!s&&s.includes(x.text)&&sha(s)===x.full_source_sha256);}
files['standard_contracts.json']=J(std);files['macro_contracts.json']=P['macro_contracts.json'];files['generated_constructor_contracts.json']=P['generated_constructor_contracts.json'];
const macros=JSON.parse(files['macro_contracts.json']);
for(const x of macros){check('whole alias '+x.name,bank[x.defining_module].text.includes(x.complete_macro));check('whole target '+x.name,bank[x.target_module].text.includes(x.complete_target_body));}
const parents=[];
for(const n of ['returning_phase43_seven_eight_eleven_one_ten_preimages','returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages']){
 const h=declaration(bank[pm].text,n,'header'),p=h.slice(h.indexOf(' :\n')+3).replace(/\s*:=\s*$/,'').trimEnd(),nn=n+'_fourth_ten_boundary',nh=declaration(source,nn,'header');
 check('whole physical parent literal '+n,nh.includes('('+p+') ∧'));
 check('whole old proof retained '+n,declaration(source,nn,'full').includes('refine ⟨hKeep,?_⟩'));
 parents.push({parent:n,parent_module:pm,parent_header:h,parent_return:p,new_name:nn,new_header:nh,whole_parent_first_conjunct:true,same_Q:true});
}
files['physical_parent_preservation.json']=J(parents);
const ds=[...source.matchAll(/^(?:private )?(theorem|def|abbrev)\s+([A-Za-z0-9_]+)/gm)].map(m=>({kind:m[1],name:m[2],text:declaration(source,m[2],'full')}));
const bs=ds.filter(x=>x.kind==='theorem'),audits=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
check('ten complete bodies',bs.length===10);check('seven audit endpoints',audits.length===7);check('five full definitions',ds.length-bs.length===5);
const stripped=source.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'');
check('no proof bypass',!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(stripped));check('fixed options',source.includes('set_option autoImplicit false')&&source.includes('set_option maxHeartbeats 4000000'));
files['complete_declarations.json']=J(ds.map(x=>({...x,...ident(x.text)})));
const findings={
nine_boundary_source_scalar:'Same bounded b,c and exact b%10+1+(b+c)/10=11 imply b9,c1. Both quotient and residue are coupled.',
aligned_nine_one_source:'The same source p, actual following reverse1 u, quotient1 and aligned head9 force p14,u0.',
phase46_ten_selected:'Projects precisely the actual fourth10 row from the complete disjunction; other fourth values contradict the same ho.',
phase46_nine_complete_factor:'Expands the true low0/high1 full residual. Reverse-cons puts the reflected zero at the FRONT; the terminal coefficient is retained inside the zip.',
phase48_eight_two_complete_factor:'Expands the true target8 low0/high0 map at actual head2. Bounded F proves the reflected quotient0; the complete terminal2+carry factor remains.',
phase46_one_phase48_ten_boundary:'Reuses full4e570 target10 rows and c484 upper11 on the same L. Empty B gives [6] and is excluded explicitly. Scalar equality gives B9, C.reverse1=1; L11,U2, J.reverse1=0 and both full residual equations remain.',
eleven_one_ten_phase45_ten_boundary:'Retains entire4e570 producer. Uses actual Q45 fourth10 row; A=aligned O0 1 transports through O10 and actual P14 to C=aligned V1 1. V nonempty follows reverse1=0, not forward1=1. All Q45..49 words, bounds, true carries and two whole residuals retained.',
returning_ten_ten_terminal_domains:'Directly applies the accepted all-phase certificate at47/48/49 and definitionally reduces its exact accepted finite tables. No domain-certificate proof replay.',
returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary:'Keeps the complete literal physical parent first, then attaches same-Q whole joined producer, boundary and actual accepted terminals under precisely h11,c1,t10,fourth10.',
returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary:'Keeps the complete original-cut parent including P and Q12=P++[2]; same conditional boundary and actual terminals follow without dropping prior returns.'
};
files['body_findings.json']=J(bs.map(x=>{check('complete body finding '+x.name,!!findings[x.name]);return{name:x.name,body:ident(x.text),finding:findings[x.name],status:'AUTHOR_ARGUMENT_SOURCE_ONLY_NATIVE_PENDING'};}));
const adopted=[];
for(const [label,dir,expect,count] of [['parent4e_tail492','second8_eleven_one_ten_preimages_tail_peer','4e5706a4083ad4b5fe6604bf5e644d10c7e030f0087aeef99520d274472d3f4c',492],['genericc484_cap569','second8_eleven_one_sixteen_preimages_cap_peer','c484c00545c6591c09b3c1f43354f9586dd7277416c1653edb5a6fbc9d5d3b02',569]]){
 const mt=read(dir+'/COMPLETE_PEER_MAP.json'),M=JSON.parse(mt),rt=read(dir+'/review.json'),R=JSON.parse(rt),bt=read(dir+'/LOCAL_BINDING.json');
 check('peer exact subject '+label,R.subject.sha256===expect);
 check('peer full success '+label,R.validation.independent_checks===count&&R.validation.failed===0);
 for(const [p,s]of Object.entries(M.files))check('peer unchanged file '+label+'/'+p,read(dir+'/'+p)===s);
 const pr='adopted_peers/'+label+'/';files[pr+'review.json']=rt;files[pr+'LOCAL_BINDING.json']=bt;files[pr+'COMPLETE_PEER_MAP.json']=mt;
 adopted.push({label,subject:R.subject,report:ident(rt),map:ident(mt),binding:ident(bt),complete_peer_files:Object.keys(M.files).length,reviewed_check_count:count,proof_replays:0});
}
files['authority/complete_parent_peer_adoption.json']=J(adopted);
files['authority/accepted_domain_bindings.json']=read('root106_domain_lookup/SOURCE_BINDING.json');
files['supplier_bindings.json']=J(Object.entries(bank).map(([m,x])=>({module:m,...ident(x.text),accepted_ordinal:(()=>{const i=core.pairs.findIndex(p=>p.module===m&&p.source_sha256===x.sha256);return i<0?null:i+1;})(),new_acceptance_claim:false})));
files['history/rejected_terminal_shortcut.json']=read('second8_eleven_one_ten_ten/history/rejected_terminal_shortcut.json');
files['history/author_header_offset_failure.cjs']=read('second8_eleven_one_ten_ten/history/author_header_offset_failure.cjs');
files['history/author_header_offset_failure.json']=J({status:'METADATA_ONLY_FIXED_BEFORE_SEAL',error:'Whole physical parent literal check failed because the delimiter space-colon-newline has length3, not4.',correction:'Use offset+3 to retain the complete original leading indentation.',lean_source_changed:false,native_execution:false});
files['source_identity.json']=J({module:mod,...ident(source),bodies:10,audits:7,definitions:5,status:'SOURCE_ONLY_UNCOMPILED'});
files['actual_carry_substitution.json']=J({actual_words:{Q45:'8::9::5::10::14::V',Q46:'(18::11::1::9::C)++[14]',Q47:'16::11::3::11::J',Q48:'14::3::8::2::F',Q49:'7::8::11::10::S'},alignments:{C:'aligned V1 1',F:'aligned J1 1'},whole_maps:{J:'zip(digits C0++[4+exitCarry C0],0::reverse(digits C.reverse1))',S:'twoPhase48Tail F=S++[4]'},actual_carries:{V_forward1:1,V_reverse1:0,C_reverse1:1,J_forward1:1,J_reverse1:0,S_forward1:0},accepted_domains:{phase47:[10],phase48:[2],phase49:[4,8]},whole_branch_exclusion:false});
files['mathematical_statement.md']='# Actual t10 / fourth10 complete boundary\n\nSource-only; native verification pending. Reuses entire4e570 and c484. The actual Q45 prefix extends to8,9,5,10,14; the same suffixes give Q46=(18,11,1,9,C)++[14], Q47=16,11,3,11,J, Q48=14,3,8,2,F and Q49=7,8,11,10,S. Both whole residual maps and both full physical parents remain. V is nonempty because its actual reverse1 exit is0. The accepted domain certificate supplies phase47/48/49 last domains10/2/4-or8 without replay.\n\nThe reflected zero in the phase46 residual is at the front, so a proposed terminal4/5 contradiction was rejected and preserved. This source is a necessary boundary, not a t10/fourth10 exclusion or a P196 resolution.\n';
files['status.json']=J({schema:'p196-t10-fourth10-author/v1',module:mod,status:'SOURCE_ONLY_PENDING_INDEPENDENT_TAIL_PEER_AND_NATIVE',source:ident(source),source_bodies:10,public_audits:audits,project_contracts:contracts.length,complete_suppliers:Object.keys(bank).length,standards:std.length,pure_aliases:macros.length,accepted_authority:648,canonical_main_integration:false,subject_execution:false,proof_replays:0,unresolved:'t10/fourth10 boundary is necessary only; fourth17 remains separate.'});
files['validation/author_checks.json']=J({status:'PASS',checks,proof_or_validator_replays:0});files['validation/prepare_author_packet.cjs']=fs.readFileSync(__filename,'utf8');
fs.mkdirSync(OUT,{recursive:true});for(const [p,s]of Object.entries(files)){const q=path.join(OUT,p);fs.mkdirSync(path.dirname(q),{recursive:true});fs.writeFileSync(q,s);}
files['MANIFEST.json']=J({schema:'p196-t10-fourth10-manifest/v1',files:Object.fromEntries(Object.entries(files).map(([p,s])=>[p,ident(s)]))});fs.writeFileSync(path.join(OUT,'MANIFEST.json'),files['MANIFEST.json']);
const binding={schema:'p196-t10-fourth10-binding/v1',module:mod,source:ident(source),status:'SOURCE_ONLY_UNCOMPILED',files:Object.fromEntries(Object.entries(files).map(([p,s])=>[p,ident(s)])),file_count:Object.keys(files).length,file_bytes:Object.values(files).reduce((n,s)=>n+Buffer.byteLength(s),0),independent_peer:'PENDING_TAIL',native:false};
const bt=J(binding),mt=J({schema:'p196-t10-fourth10-complete-author-map/v1',module:mod,status:binding.status,files,local_binding:binding,local_binding_text:bt,local_binding_identity:ident(bt)});
fs.writeFileSync(path.join(DIR,'LOCAL_BINDING.json'),bt);fs.writeFileSync(path.join(DIR,'COMPLETE_AUTHOR_MAP.json'),mt);
for(const[p,s]of Object.entries(files))check('fresh complete output '+p,fs.readFileSync(path.join(OUT,p),'utf8')===s);
fs.writeFileSync(path.join(DIR,'SOURCE_IDENTITY.json'),files['source_identity.json']);
console.log(J({status:'PASS',source:ident(source),map:ident(mt),binding:ident(bt),files:binding.file_count,file_bytes:binding.file_bytes,checks:checks.length,project_contracts:contracts.length,suppliers:Object.keys(bank).length,standards:std.length,macros:macros.length}));
