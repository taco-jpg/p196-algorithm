function reviewNative5(I,H){
 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const doc=k=>JSON.parse(I[k].raw),sel=(o,p)=>p.reduce((v,k)=>v[k],o);
 const funcs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],s.slice(v.index,a[i+1]?.index??s.length)]));};
 const imports=s=>[...s.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const audits=(s,ns)=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:ns+"."+x[1]);
 const M=doc("manifest"),O=doc("old_manifest"),D=doc("inverse"),P=doc("providers"),A98=doc("actual98"),A3=doc("adoption3"),C4=doc("context1004"),A4=doc("adoption4"),C6=doc("context1006"),G=doc("overlay");
 const c=I.controller.raw,old=I.old_controller.raw,cf=funcs(c),of=funcs(old),norm=s=>s.replaceAll("finite196-native4","finite196-native5").replaceAll("FINITE196_NATIVE4","FINITE196_NATIVE5");
 for(const [k,w]of Object.entries(I))add("whole input identity "+k,eq(H.textPin(w.raw),w.pin));
 add("closed executed Native4 baseline",doc("old_peer").status==="CLOSED_COMPACT_FINITE196_NATIVE4_CONTROL"&&eq(doc("old_peer").subject.controller,I.old_controller.pin)&&doc("old_peer").findings.length===0);
 add("whole inverse source documents",D.before_full_utf8===old&&D.after_full_utf8===c&&eq(D.before,I.old_controller.pin)&&eq(D.after,I.controller.pin));
 add("exact six permitted regions",D.regions.length===6);
 let f=old;for(const [i,r]of D.regions.entries()){
  if(r.global){add("forward global cardinality "+i,f.split(r.before).length-1===r.occurrences);f=f.replaceAll(r.before,r.after);}
  else{add("forward exact region "+i,f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}
 }add("complete forward controller bytes",f===c);
 let b=c;for(const [i,r]of [...D.regions].reverse().entries()){
  if(r.global){add("reverse global cardinality "+i,b.split(r.after).length-1===r.occurrences);b=b.replaceAll(r.after,r.before);}
  else{add("reverse exact region "+i,b.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);}
 }add("complete reverse controller bytes",b===old);
 add("all top level function names literal",eq(Object.keys(cf),Object.keys(of)));
 for(const name of Object.keys(cf).filter(x=>x!=="validate_inputs"))add("whole retained function "+name,cf[name]===norm(of[name]),{literal:cf[name]===of[name]});
 const vr=D.regions[5],oldv=norm(of.validate_inputs);
 add("validator only measured consumption block",oldv.includes(vr.before)&&oldv.replace(vr.before,vr.after)===cf.validate_inputs);
 add("manifest pin constant",eq(JSON.parse(c.match(/^MANIFEST_PIN=(.+)$/m)[1]),I.manifest.pin));
 add("expected counts constant",eq(JSON.parse(c.match(/^EXPECTED_COUNTS=(.+)$/m)[1]),M.counts));
 add("current1006 constant",/^CURRENT_CONSUMED_COUNT=1006$/m.test(c));
 for(const field of ["runtime","limits","preservation","repository"])add("retained manifest "+field,eq(M[field],O[field]));
 for(const field of ["qualified106","actual98","adoption","current1004","binary_full_readback"])add("retained original provider authority "+field,eq(M.baseline[field],O.baseline[field]));
 add("current historical adoption pinned",eq(M.baseline.native4_adoption,I.adoption4.pin));
 add("current exclusion pinned",eq(M.baseline.current1006,I.context1006.pin)&&eq(M.current_consumption.authority,I.context1006.pin));
 add("source checkpoint exact CP656",M.baseline.checkpoint==="13da52a8bf894c9e885ea8dd92f426dd5bac7acb"&&M.source_checkpoints[0].commit===M.baseline.checkpoint);
 add("batch schema and paths",M.schema==="P196_FINITE196_NATIVE5_MANIFEST_V1"&&M.checkpoint_root==="research/checkpoints/494839-finite196-native5"&&M.activation_path===M.checkpoint_root+"/ACTIVATE.json"&&M.workflow_path===".github/workflows/research-494839-finite196-native5-once.yml");
 add("qualified106 unchanged full provider table",eq(M.baseline.qualified106,I.providers.pin)&&P.providers.length===106&&P.providers.reduce((s,x)=>s+x.object.bytes,0)===60504424);
 add("literal first98 rows",eq(P.providers.slice(0,98),A98.providers));
 add("literal motif five",eq(P.providers.slice(98,103),doc("motif_mount").providers));
 add("literal modular three",P.providers.slice(103).every((p,i)=>{const r=doc("modular_recovery").restored[i];return eq(p.source,r.source)&&eq(p.object,r.object)&&p.module===r.module&&p.provider_compiler_invocations===0&&p.imported_type_audit_invocations===0&&p.new_full_public_type_credit===0;}));
 add("prior actual98 schema and totals",A98.schema==="P196_ACTUAL98_QUALIFIED_PROVIDER_TABLE_V1"&&A98.status==="ACTUAL_COMPLETE_FINITE196_NATIVE3_PARTITION_ADOPTED"&&A98.counts.total_object_bytes===54315488);
 add("prior Native3 full qualification",A3.status==="VERIFIED_COMPLETE_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS"&&A3.origin.run_id===53127317652&&A3.provider_count_after_admission===98&&A3.findings.length===0&&A3.source_and_type_admissions.length===4&&A3.rejected_sources.length===0);
 add("prior1004 exact authority",C4.schema==="P196_CURRENT_ORIGINAL1004_CONSUMPTION_V1"&&C4.status==="ROOT_ADOPTED_CURRENT_EXACT1004"&&eq(C4.native3_adoption,I.adoption3.pin)&&C4.count===1004&&new Set(C4.excluded_source_ids).size===1004);
 const failureOK=(a,cc)=>a.schema==="P196_FINITE196_NATIVE4_ROOT_ADOPTION_V1"&&a.status==="ROOT_ADOPTED_COMPLETE_FAILURE_PARTITION_ZERO_ADMISSIONS"&&a.origin.run_id===53132028288&&eq(a.prior_adoption,I.adoption3.pin)&&eq(a.qualified_providers,I.providers.pin)&&eq(a.findings,[])&&eq(a.source_and_type_admissions,[])&&a.provider_count_after_admission===106&&eq(a.consumed,a.rejected_sources)&&a.consumed.length===2&&a.uninvoked.length===2&&cc.schema==="P196_CURRENT_ORIGINAL1006_CONSUMPTION_V1"&&cc.status==="ROOT_ADOPTED_CURRENT_EXACT1006"&&eq(cc.prior_context,I.context1004.pin)&&eq(cc.native4_adoption,I.adoption4.pin)&&eq(cc.entered_native4,a.consumed)&&eq(cc.native4_uninvoked,a.uninvoked)&&cc.count===1006&&eq(cc.excluded_source_ids,[...new Set([...C4.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort())&&cc.excluded_source_ids.length===1006;
 add("new failure gate actual documents satisfy all predicates",failureOK(A4,C6));
 add("manifest exact1006 exclusion bytes",eq(M.current_consumption.excluded_source_ids,C6.excluded_source_ids)&&M.current_consumption.count===1006);
 add("exact Native4 rejects only",eq(A4.consumed.map(x=>x.source.git_blob),["f8c3306de1dd62549f3339722b5b2dbce8c1edfd","c75c09c84a3d348a5702105cb13e7d8494a5d6d2"]));
 for(const [i,t]of M.build_order.entries()){
  const a=doc("api"+i),peer=doc("peer"+i),s=I["source"+i],d=I["driver"+i],oldTarget=O.build_order[i];
  add("target "+i+" exact index/module order",t.index===i&&t.module===oldTarget.module&&t.role==="new_guard_source");
  add("target "+i+" source and driver pins",eq(t.source,s.pin)&&eq(t.public_type_audit.source,d.pin));
  add("target "+i+" full API identities",a.subject.module===t.module&&eq(a.subject.source,s.pin)&&eq(a.subject.driver,d.pin)&&eq(t.api,I["api"+i].pin));
  add("target "+i+" source selector bytes",sel(a,t.api_source_text_path)===s.raw);
  add("target "+i+" driver selector bytes",sel(a,t.api_driver_text_path)===d.raw);
  add("target "+i+" exact closed independent peer",peer.status===t.peer_status&&t.peer_status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&eq(sel(peer,t.peer_findings_check.path),[])&&eq(peer.subject.source,s.pin)&&eq(peer.subject.driver,d.pin)&&eq(peer.subject.API,t.api)&&eq(t.peer,I["peer"+i].pin));
  add("target "+i+" unchanged driver from Native4",eq(d.pin,oldTarget.public_type_audit.source));
  add("target "+i+" exact original audit sequence",eq(t.audits,oldTarget.audits)&&eq(sel(a,t.api_ordered_audits_path),t.audits)&&eq(audits(s.raw,t.namespace),t.audits)&&eq(audits(d.raw,t.namespace),t.audits));
  add("target "+i+" exact import text",eq(imports(s.raw),t.imports)&&eq(imports(d.raw),[t.module]));
  add("target "+i+" safe literal module paths",/^P196\.[A-Za-z0-9_.]+$/.test(t.module)&&t.relative_source===t.module.replaceAll(".","/")+".lean"&&t.public_type_audit.relative_source===t.module.replaceAll(".","/")+"ImportedPublicTypes.lean");
  add("target "+i+" fresh source unconsumed",!C6.excluded_source_ids.includes(t.source.git_blob));
  add("target "+i+" no forbidden source or driver tokens",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(s.raw)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(d.raw));
  add("target "+i+" complete type count and mapping",a.public_types.length===t.public_type_audit.public_type_count&&eq(M.public_type_audits_by_module[t.module],t.public_type_audit)&&eq(t.public_type_audit.audits,t.audits));
  for(const [j,row]of a.public_types.entries()){
   add("target "+i+" full imported example "+j,typeof row.full_example==="string"&&d.raw.includes(row.full_example));
   add("target "+i+" full type source owner "+j,eq(row.source,s.pin));
  }
  if(i<2)add("target "+i+" fresh measured successor identity",t.source.git_blob!==oldTarget.source.git_blob&&A4.consumed[i].source.git_blob===oldTarget.source.git_blob);
  else add("target "+i+" exact uninvoked identity remains literal",eq(t.source,oldTarget.source)&&eq(t.source,A4.uninvoked[i-2].source)&&!A4.uninvoked[i-2].consumed);
 }
 const available=new Set(P.providers.map(p=>p.module));
 for(const t of M.build_order){add("topological import closure "+t.module,!available.has(t.module)&&t.imports.every(m=>available.has(m)||["Std","Lean"].includes(m)));available.add(t.module);}
 add("all source identities distinct",new Set(M.build_order.map(t=>t.source.git_blob)).size===4);
 const counts={copied_providers:P.providers.length,copied_object_bytes:P.providers.reduce((s,p)=>s+p.object.bytes,0),new_sources:M.build_order.length,source_bytes:M.build_order.reduce((s,t)=>s+t.source.bytes,0),drivers:Object.keys(M.public_type_audits_by_module).length,driver_bytes:M.build_order.reduce((s,t)=>s+t.public_type_audit.source.bytes,0),public_types:M.build_order.reduce((s,t)=>s+t.public_type_audit.public_type_count,0),ordered_audits:M.build_order.reduce((s,t)=>s+t.audits.length,0)};
 add("derived frozen counts all exact",eq(counts,M.counts)&&eq(counts,{copied_providers:106,copied_object_bytes:60504424,new_sources:4,source_bytes:35518,drivers:4,driver_bytes:7804,public_types:22,ordered_audits:11}));
 add("whole workflow is exact identity and pin derivative",I.workflow.raw===I.old_workflow.raw.replaceAll("finite196 native4","finite196 native5").replaceAll("finite196-native4","finite196-native5").replaceAll(JSON.stringify(I.old_controller.pin),JSON.stringify(I.controller.pin)));
 add("whole publisher only namespace successor",I.publisher.raw===I.old_publisher.raw.replaceAll("finite196_native4","finite196_native5").replaceAll("finite196-native4","finite196-native5").replaceAll("FINITE196_NATIVE4","FINITE196_NATIVE5").replaceAll("native4","native5").replaceAll("Native4","Native5"));
 const must=[["workflow first only",'github.run_attempt == 1 && github.run_number == 1',I.workflow.raw],["workflow exact temp writer",'"p196-finite196-native5-controller.py"',I.workflow.raw],["workflow exact temp reader",'run: python3 "$RUNNER_TEMP/p196-finite196-native5-controller.py"',I.workflow.raw],["workflow always preserve",'if: always()',I.workflow.raw],["activation current control peer",'CLOSED_COMPACT_FINITE196_NATIVE5_CONTROL',cf.activation_guard],["activation current schema",'P196_FINITE196_NATIVE5_ACTIVATION_V1',cf.activation_guard],["publisher exact stage status",'status!=="ALL_PATHS_MATCH"',I.publisher.raw],["publisher no repeated activation",'load("finite196_native5_activation_successful")',I.publisher.raw],["publisher absent activation",'d.some(x=>x.name==="ACTIVATE.json")',I.publisher.raw],["publisher expected-head nonforced",'expected_sha:head,sha:cm.structuredContent.sha,force:false',I.publisher.raw],["publisher one-file activation",'const entries=[{path:root+"/ACTIVATE.json"',I.publisher.raw],["publisher current peer",'load("finite196_native5_peer_pin")',I.publisher.raw],["publisher current release",'load("finite196_native5_release_pin")',I.publisher.raw]];
 for(const [name,needle,text]of must)add(name,text.includes(needle));
 add("publisher exactly five parent reads",I.publisher.raw.includes('const expected=[["controller"')&&["controller","manifest","workflow","peer","release"].every(k=>I.publisher.raw.includes('["'+k+'"')));
 add("validation occurs before restore/runtime/source calls",cf.main.indexOf("validate_inputs()")<cf.main.indexOf("restore_qualified(")&&cf.main.indexOf("restore_qualified(")<cf.main.indexOf("install_runtime(")&&cf.main.indexOf("install_runtime(")<cf.main.indexOf("invoke_original_guard("));
 add("source admission requires imported type PASS",cf.main.includes('if audit["status"] == "PASS":')&&cf.main.includes('ready[target["module"]]')&&cf.main.includes("dest.unlink()"));
 add("provider restoration has no compiler call",!/\b(?:subprocess|invoke_original_guard|import_type_audit|install_runtime)\b/.test(cf.restore_qualified));
 add("frozen consumption block exact supplied deriver literal",I.deriver.raw.includes(vr.before)&&I.deriver.raw.includes(vr.after));
 add("builder current exclusion check",I.builder.raw.includes('load("native4_current1006").excluded_source_ids.includes(source.git_blob)'));
 add("builder prior qualification kept",I.builder.raw.includes('actual98:load("native3_actual98_pin")')&&I.builder.raw.includes('native4_adoption:load("native4_adoption_pin")'));
 add("graph overlay authority",eq(G.qualified106,I.providers.pin)&&eq(G.current1006,I.context1006.pin)&&G.graphs.length===4);
 const pm=new Map(P.providers.map(p=>[p.module,p])),tm=new Map(M.build_order.map(t=>[t.module,t]));
 for(const [i,g]of G.graphs.entries()){
  const closure=doc("closure"+i),nodes=closure.modules??closure.nodes;
  add("graph "+i+" current API and closure",eq(g.api,I["api"+i].pin)&&eq(g.closure,I["closure"+i].pin)&&nodes.length===g.modules&&g.rows.length===g.modules);
  const nm=new Map(nodes.map(n=>[n.module,n]));
  for(const row of g.rows){const n=nm.get(row.module),p=pm.get(row.module),t=tm.get(row.module);add("graph source "+i+" "+row.module,!!n&&eq(row.source,n.source)&&(p?eq(row.source,p.source):!!t&&eq(row.source,t.source)));add("graph qualification "+i+" "+row.module,p?eq(row.object,p.object)&&row.qualification==="EXACT_EXISTING_PROVIDER_SCOPE":row.object===undefined&&row.qualification==="FRESH_NATIVE5_PENDING");}
 }
 const cp=x=>JSON.parse(JSON.stringify(x));
 const negative=[];
 let aa=cp(A4),cc=cp(C6);aa.source_and_type_admissions=[{}];negative.push(["invented admission",aa,cc]);
 aa=cp(A4);cc=cp(C6);aa.qualified_providers={...aa.qualified_providers,git_blob:"0".repeat(40)};negative.push(["wrong provider authority",aa,cc]);
 aa=cp(A4);cc=cp(C6);cc.excluded_source_ids=cc.excluded_source_ids.filter(x=>x!==aa.consumed[0].source.git_blob);negative.push(["omitted rejected identity",aa,cc]);
 aa=cp(A4);cc=cp(C6);cc.excluded_source_ids=[...new Set([...cc.excluded_source_ids,aa.uninvoked[0].source.git_blob])].sort();negative.push(["invented uninvoked consumption",aa,cc]);
 aa=cp(A4);cc=cp(C6);cc.entered_native4=cc.entered_native4.slice(1);negative.push(["wrong entered partition",aa,cc]);
 aa=cp(A4);cc=cp(C6);cc.excluded_source_ids=[...cc.excluded_source_ids].reverse();negative.push(["wrong frozen order",aa,cc]);
 for(const [name,aa,cc]of negative)add("new guard rejects "+name,!failureOK(aa,cc));
 const findings=checks.filter(x=>!x.pass);
 return {schema:"P196_NATIVE5_DISTINCT_COMPLETE_CONTROL_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,scope:"Pure JavaScript comparisons and six isolated current-consumption predicate cases. No subject controller, builder, publisher, compiler, source, driver, helper or observer executed."};
}
