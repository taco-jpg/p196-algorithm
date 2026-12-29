"use strict";
return function checkCurrentIntegration(H,input){
 const rows=[],check=(name,passed)=>{rows.push({name,passed:!!passed});if(!passed)throw Error(name);};
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),same=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const body=r=>r.complete_utf8??r.body,doc=r=>JSON.parse(body(r));
 function auth(label,r){check(label+" whole identity",typeof body(r)==="string"&&same(H.pin(body(r)),r.identity));return doc(r);}
 const R=input.components;
 check("exact current components status",R.status==="SOURCE_COMPONENTS_UNAPPROVED_UNEXECUTED");
 const C=auth("current consumer",R.consumer_SOURCE),F=auth("current Final11",R.Final11_SOURCE),W=auth("complete correspondence",R.whole_correspondence);
 const S=auth("genuine producer selection",input.producer_selection),P=auth("current producer SOURCE",input.producer_source);
 const RR=auth("genuine Root producer review",input.producer_root_review),IR=auth("independent producer review",input.producer_independent_review);
 check("Root selected SOURCE and exact reviews",S.issuer==="/root"&&S.status==="EXACT_REVIEWED_SOURCE_ONLY"&&same(S.producer_source,input.producer_source.identity)&&same(S.root_source_review,input.producer_root_review.identity)&&same(S.independent_source_review,input.producer_independent_review.identity));
 check("Root and peer actual SOURCE decisions",RR.issuer==="/root"&&RR.status==="ACCEPT_CURRENT_NATIVE_PRODUCER_SOURCE_ONLY"&&IR.decision==="PASS_CURRENT_BOUND_SOURCE_ONLY");
 check("current component selections agree",same(C.producer_selection,input.producer_selection.identity)&&same(F.producer_selection,input.producer_selection.identity)&&same(R.producer_selection,input.producer_selection.identity)&&same(S.donor_data_selection,input.donor_selection.identity)&&same(R.donor_DATA_selection,input.donor_selection.identity));
 for(const k of ["actual_authority","actual_controller","actual_run","actual_native"])check("genuine selection remains SOURCE-only "+k,S[k]===null);
 const oldC=JSON.parse(input.base_inputs.consumer_source_utf8),oldF=JSON.parse(input.base_inputs.final11_source_utf8),oldT=JSON.parse(input.base_inputs.progress_fixture_source_utf8);
 const old={},current={},producer={};
 function add(map,path,r){check("unique complete role "+path,typeof path==="string"&&!Object.hasOwn(map,path));map[path]={raw:body(r),identity:r.identity};}
 for(const r of oldC.records)for(const role of r.roles)if(role.startsWith("current/")&&!["current/correspondence.json","current/author-checks.json","current/native-request.template.json"].includes(role))add(old,"consumer/"+role.slice(8),r);
 for(const r of oldC.records)if(r.roles.includes("author/test_continuation_consumer.py"))add(old,"consumer/author/test_continuation_consumer.py",r);
 for(const r of oldF.records)if((r.path??r.role).startsWith("after/"))add(old,"final11/"+(r.path??r.role).slice(6),r);
 for(const r of oldT.records)if((r.path??r.role).startsWith("fixture/"))add(old,"final11/"+(r.path??r.role).slice(8),r);
 for(const [prefix,d]of [["consumer/",C],["final11/",F]])for(const r of d.records){add(current,prefix+r.path,r);check("current leaf identity "+prefix+r.path,same(H.pin(body(r)),r.identity));}
 for(const r of P.records)for(const role of r.roles??[r.role??r.path])producer[role.replace(/^current\//,"")]={raw:body(r),identity:r.identity};
 check("exact finite domain49",Object.keys(current).length===49&&eq(Object.keys(current).sort(),Object.keys(old).sort()));
 check("exact35changed14literal",W.pairs.length===35&&R.changed_paths.length===35&&R.unchanged_paths.length===14&&eq(W.pairs.map(p=>p.path),R.changed_paths));
 const names=new Set();
 function apply(raw,spans,label){
  let value=raw;
  for(let n=0;n<spans.length;n++){const s=spans[n];check(label+" span types "+n,Number.isSafeInteger(s.offset)&&s.offset>=0&&typeof s.remove==="string"&&typeof s.insert==="string");
   let cut=0,offset=0;while(cut<value.length&&offset<s.offset){const point=value.codePointAt(cut),width=point>65535?2:1;offset+=point<128?1:point<2048?2:point<65536?3:4;cut+=width;}
   check(label+" exact byte boundary "+n,offset===s.offset);
   check(label+" exact span preimage "+n,value.slice(cut,cut+s.remove.length)===s.remove);
   value=value.slice(0,cut)+s.insert+value.slice(cut+s.remove.length);
  }return value;
 }
 for(const p of W.pairs){
  check("unique changed correspondence "+p.path,!names.has(p.path));names.add(p.path);
  const a=old[p.path],b=current[p.path];check("whole predecessor join "+p.path,!!a&&body(p.before)===a.raw&&same(p.before.identity,a.identity));
  check("whole current join "+p.path,!!b&&body(p.after)===b.raw&&same(p.after.identity,b.identity));
  check("before identity "+p.path,same(H.pin(body(p.before)),p.before.identity));
  check("after identity "+p.path,same(H.pin(body(p.after)),p.after.identity));
  check("exact forward "+p.path,apply(body(p.before),p.forward,p.path+" forward")===body(p.after));
  check("exact inverse "+p.path,apply(body(p.after),p.inverse,p.path+" inverse")===body(p.before));
  check("one literal span each way "+p.path,p.forward.length===1&&p.inverse.length===1);
 }
 for(const p of R.unchanged_paths)check("whole literal unchanged "+p,current[p].raw===old[p].raw&&same(current[p].identity,old[p].identity));
 function functionText(raw,name){const m=new RegExp("^def "+name+"\\(","m").exec(raw);if(!m)throw Error("Missing function "+name);const lines=raw.slice(m.index).split(/(?<=\n)/);let len=lines[0].length;for(let i=1;i<lines.length;i++){if(lines[i].trim()&&!/^\s/.test(lines[i])&&!lines[i].startsWith("#"))break;len+=lines[i].length;}return raw.slice(m.index,m.index+len);}
 const fnames=s=>[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 const coreC="consumer/consumer/package_native_evidence.py",coreF="final11/core/controls/final11.py";
 const declarationSummary=[];
 for(const p of [coreC,coreF,"consumer/consumer/bootstrap_native.py","consumer/consumer/export_successful_outputs.py","consumer/consumer/preserve_outputs.py","final11/host/source/host_final11.py"]){
  const a=fnames(old[p].raw),b=fnames(current[p].raw);check("top-level function names literal "+p,eq(a,b));
  const changed=a.filter(n=>functionText(old[p].raw,n)!==functionText(current[p].raw,n));
  check("exact function change domain "+p,eq(changed,[coreC,coreF].includes(p)?["validate_full_progress"]:[]));
  for(const n of a)if(!changed.includes(n))check("function literal "+p+"::"+n,functionText(old[p].raw,n)===functionText(current[p].raw,n));
  declarationSummary.push({path:p,total:a.length,changed});
 }
 const v=functionText(current[coreC].raw,"validate_full_progress");
 check("same full current validator in both consumers",v===functionText(current[coreF].raw,"validate_full_progress"));
 for(const n of ["validate_full_progress_metadata","validate_full_current_policy_tests"]){
  check("shared helper exact "+n,functionText(current[coreC].raw,n)===functionText(current[coreF].raw,n));
  check("unchanged prior helper "+n,functionText(current[coreC].raw,n)===functionText(old[coreC].raw,n));
 }
 check("complete prior-execution equality",v.includes("prior_execution == FULL_PROGRESS_PRIOR_EXECUTION")&&v.includes('prior_execution.get("mode") == "same-policy-build-progress"'));
 check("zero inherited replay credit",v.includes('prior_execution.get("accepted_unchanged_count_required") == 0')&&v.includes('prior_execution.get("inherited_replay_acceptance") is False')&&v.includes('replay.get("previous_binding_matches") is False'));
 check("exact observed complete inventory",v.includes("len(members) == FULL_PROGRESS_DONOR_MEMBER_COUNT")&&v.includes('"regular_members") == FULL_PROGRESS_DONOR_MEMBER_COUNT')&&R.observed_donor_member_count===58);
 for(const text of ["Duplicate original donor member","COMPLETE_SIZE_CRC_HASH_READBACK","The exact saved marker or bounded compact preflight differs","Original complete marker/source/runtime/census correspondence differs","The original ledger role must exist exactly when the authenticated census lists it","Only the exact donor26/28 to current29/31 policy transition is admitted","The reviewed complete-contract gate is literal on both sides"])check("preserved strict rejection "+text,v.includes(text));
 check("complete forty-case admission remains reached",v.trimEnd().endsWith("validate_full_current_policy_tests(actual, before, source_root)"));
 function pythonLiteral(raw){let out="",q=null,escaped=false;for(let i=0;i<raw.length;){const c=raw[i];if(q){out+=c;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===q)q=null;i++;continue;}if(c==='"'){q=c;out+=c;i++;continue;}const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));if(m){const x=m[0];if(!["True","False","None"].includes(x))throw Error("Unsupported literal token "+x);out+=({True:"true",False:"false",None:"null"})[x];i+=x.length;}else{out+=c;i++;}}return JSON.parse(out);}
 function constant(raw,name){const list=raw.split("\n").filter(l=>l.startsWith(name+" = "));if(list.length!==1)throw Error("Constant "+name);return pythonLiteral(list[0].slice(name.length+3));}
 const donor=JSON.parse(producer["donor.json"].raw),template=JSON.parse(producer["binding-template.json"].raw),manifest=JSON.parse(producer["source-manifest.json"].raw);
 for(const path of [coreC,coreF]){
  const raw=current[path].raw;
  check("whole prior constant exact "+path,eq(constant(raw,"FULL_PROGRESS_PRIOR_EXECUTION"),input.prior_execution));
  check("whole donor constant exact "+path,eq(constant(raw,"FULL_PROGRESS_DONOR"),donor));
  check("observed member constant exact "+path,constant(raw,"FULL_PROGRESS_DONOR_MEMBER_COUNT")===58);
  if(path===coreC){
   check("current producer manifest constant "+path,same(constant(raw,"FULL_PRODUCER_MANIFEST"),producer["source-manifest.json"].identity));
   check("current producer contract constant "+path,same(constant(raw,"FULL_PRODUCER_CONTRACT"),producer["contract.json"].identity));
  }
 }
 check("current source donor runtime remains unaccepted",donor.cache_availability===null&&donor.completed_build_count===null&&donor.native_acceptance===false);
 check("current donor exact failed attempt",donor.run_id==="52441574576"&&donor.attempt===1&&donor.job_id==="162225651832"&&donor.controller_commit==="bae9e5842ea58076f1ebaaca102e8846daa67429");
 check("current marker receipt only",donor.marker.bytes===8014721&&donor.marker.sha256==="a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b");
 check("manifest role-interface completion",same(manifest.original_role_interface,producer["role-interface.json"].identity));
 const inv=auth("adopted original inventory",input.donor_records["member-inventory.json"]);
 check("observed58 comes from exact complete inventory",inv.regular_members===58&&inv.members.length===58);
 for(const [name,item]of Object.entries(donor.files))if(name!=="final-binding.json")check("exact adopted donor role "+name,same(item.identity,input.donor_records[name].identity));
 check("whole741f binding remains required",same(donor.files["final-binding.json"].identity,R.complete_prior_progress)&&same(R.complete_prior_progress,input.prior_binding));
 const cp=JSON.parse(current["consumer/consumer-manifest.json"].raw),cc=JSON.parse(current["consumer/consumer-contract.json"].raw),fm=JSON.parse(current["final11/core/source-manifest.json"].raw),fp=JSON.parse(current["final11/core/controls/final11-plan.json"].raw),oldfp=JSON.parse(old["final11/core/controls/final11-plan.json"].raw);
 for(const [name,pin]of Object.entries(cp.files))check("consumer manifest leaf "+name,same(pin,current["consumer/consumer/"+name].identity));
 check("consumer contract exact current core and manifest",same(cc.helper,current[coreC].identity)&&same(cc.source_manifest,current["consumer/consumer-manifest.json"].identity));
 check("consumer producer selection joins",same(cp.producer_source,input.producer_source.identity)&&same(cp.producer_independent_SOURCE,input.producer_independent_review.identity)&&same(cp.producer_manifest,producer["source-manifest.json"].identity));
 check("Final11 selects exact current consumer",same(F.consumer_SOURCE,R.consumer_SOURCE.identity)&&same(fm.native_packager.packet,R.consumer_SOURCE.identity)&&same(fm.native_packager.source,current[coreC].identity)&&same(fm.native_packager.manifest,current["consumer/consumer-manifest.json"].identity)&&same(fm.native_packager.contract,current["consumer/consumer-contract.json"].identity));
 for(const name of ["canonical_gate_sources","python_tool_universe","maintenance","phases","budgets","environment","boundaries","runtime_binding","authority"])check("Final11 protected plan literal "+name,eq(fp[name],oldfp[name]));
 check("exact actual discovery remains1016",fp.maintenance.test_count===1016&&eq(F.measured_discovery,oldF.measured_scope)&&eq(R.preserved_discovery_identity,oldF.measured_scope));
 check("future native input source and counts remain null",fp.native_evidence.source_binding===null&&Object.values(fp.native_evidence.source_counts).every(x=>x===null));
 check("current twelve producer controls",eq(fp.native_evidence.full_control_files,template.control_files)&&Object.keys(template.control_files).length===12);
 check("Final11 reads exact producer manifest and contract through its plan",same(fp.native_evidence.full_producer_manifest,producer["source-manifest.json"].identity)&&same(fp.native_evidence.full_producer_contract,producer["contract.json"].identity));
 check("five fresh audits and7492 replay preserved",fp.native_evidence.progress_mode_boundary.fresh_official_replays_required===7492&&fp.native_evidence.progress_mode_boundary.inherited_replay_credit===0&&fp.native_evidence.progress_mode_boundary.all_five_fresh_audits_required===true);
 for(const n of ["source","runtime_compatibility","compiler_policy","budgets","outputs","materialization"])if(Object.hasOwn(cc,n))check("consumer protected contract literal "+n,eq(cc[n],JSON.parse(old["consumer/consumer-contract.json"].raw)[n]));
 function methods(raw){const hits=[...raw.matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)],o={};for(let i=0;i<hits.length;i++){const next=i+1<hits.length?hits[i+1].index:raw.indexOf("\ndef ",hits[i].index);o[hits[i][1]]=raw.slice(hits[i].index,next<0?raw.length:next);}return o;}
 const fixtureSummary=[];
 for(const [path,count]of [["consumer/author/test_continuation_consumer.py",19],["final11/source-tests/test_final11_progress_admission.py",17]]){
  const a=methods(old[path].raw),b=methods(current[path].raw),changed=Object.keys(a).filter(k=>a[k]!==b[k]);
  check("existing fixture names "+path,Object.keys(b).length===count&&eq(Object.keys(a),Object.keys(b)));
  check("two exact fixture methods extended "+path,changed.length===2);
  for(const name of Object.keys(a))if(!changed.includes(name))check("fixture method literal "+path+"::"+name,a[name]===b[name]);
  for(const token of ["FULL_PROGRESS_PRIOR_EXECUTION","FULL_PROGRESS_DONOR_MEMBER_COUNT","expected_prior_execution","unbound_extra=True","missing-member","duplicate-member","subprocess,'Popen'","socket,'socket'","urllib.request,'urlopen'"])check("fixture rejects or isolates "+path+" "+token,current[path].raw.includes(token));
  check("fixture executes actual current validator "+path,current[path].raw.includes("C.validate_full_progress("));
  fixtureSummary.push({path,methods:count,extended:changed,actual:null});
 }
 check("fresh14 source remains whole-literal",current["final11/source-tests/test_final11_fresh_scope.py"].raw===old["final11/source-tests/test_final11_fresh_scope.py"].raw);
 check("fresh14 names",Object.keys(methods(current["final11/source-tests/test_final11_fresh_scope.py"].raw)).length===14);
 check("consumer fixture receipt not inherited",cp.author_regression_fixture.methods===19&&cp.author_regression_fixture.actual_local_receipt===null&&cc.actual_python_syntax_or_tests.receipt===null&&cp.historical_8531_author_regression_fixture.actual_local_receipt!==null);
 check("current consumer review remains null",fm.native_packager.independent_source_review===null&&fm.native_packager.actual_root_source_review===null&&fm.native_packager.actual_execution===null);
 for(const r of fm.source_only_progress_fixtures.dependencies)check("exact progress fixture dependency "+r.path,same(r,current["final11/"+r.path].identity));
 check("exact updated progress fixture",same(fm.source_only_progress_fixtures,current["final11/source-tests/test_final11_progress_admission.py"].identity)&&fm.source_only_progress_fixtures.actual_execution===null);
 const request=JSON.parse(current["consumer/baseline-only-native-request.template.json"].raw);
 check("no successful run or grant inherited",request.binding.full.run_id===null&&request.binding.full.source_binding===null&&request.binding.full.independent_acceptance===null&&request.binding.authority.fence===null&&request.binding.authority.expires_at===null&&request.binding.authority.evidence===null);
 for(const [label,d]of [["component",R],["consumer",C],["Final11",F]])for(const [k,v]of Object.entries(d))if(k.startsWith("actual_"))check("current null "+label+"/"+k,v===null);
 return {schema:"p196.current-chained-integration.author-checks.v1",status:"PASS_SOURCE_ONLY_UNEXECUTED",checks:rows.length,failed:0,rows,declaration_summary:declarationSummary,fixture_summary:fixtureSummary,changed_paths:R.changed_paths,unchanged_paths:R.unchanged_paths,method_scope:{consumer:19,fresh:14,progress:17,producer:40},qualification:"Static whole-source and exact current-data correspondence only. No Python, network, runtime, cache restore, original endpoint or acceptance execution.",actual_python:null,actual_native:null};
};