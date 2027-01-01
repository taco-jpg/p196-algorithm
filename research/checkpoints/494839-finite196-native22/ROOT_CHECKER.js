function recordNative21Authority(d,H,ck){
 const eq=H.equal,must=(x,s)=>{ck(s,x);if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native21_adoption.data,r=d.native21_ratification.data,p=d.actual159.data,old=d.actual156.data,c=d.current1075.data;
 for(const w of [d.actual159,d.current1075,d.native21_adoption,d.native21_ratification,d.actual156,d.current1071,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL159_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE21_PARTITION_ADOPTED","Actual159 schema/status");
 must(eq(p.retained_actual156,d.actual156.pin)&&eq(p.adoption,d.native21_adoption.pin)&&eq(p.current1075,d.current1075.pin),"Provider authority joins");
 must(p.providers.length===159&&eq(p.providers.slice(0,156),old.providers)&&eq(p.providers.slice(156),a.source_and_type_admissions),"First156 literal plus exact three admissions");
 must(eq(p.counts,{prior_qualified:156,new_source_and_type_admissions:3,providers:159,total_object_bytes:83752408,new_object_bytes:752584,new_public_types:7,new_ordered_audits:7})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===83752408,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE21_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE21_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===756,"Complete Native21 actual partition");
 must(eq(a.origin,{run_id:53194254423,job_id:164726450131,head:"2fde3980317d01934fd35259492d77127cd87a34",stage:"f773d151d1600c04a0cd13334c9c0b47167dc54e",attempt:1,run_number:1}),"Original Native21 origin");
 must(a.original_provider_count===156&&a.provider_count_after_admission===159&&a.new_original_object_bytes===752584&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual156,d.actual156.pin)&&eq(a.prior_adoption,d.native20_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===3&&a.consumed.length===4&&a.rejected_sources.length===1&&a.uninvoked.length===1&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"Three admitted four consumed one rejected one uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"]),"Exact previous dispositions");
 for(let i=0;i<5;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===(i!==1),"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.consumed.map(x=>x.index),[0,2,3,4]),"Only actual entered source identities");
 const expectedObjects=[
  ["2fb6751a8ee962375684dbadeff64e10a07dc7e6",490368,"e9f8ac539961b98b98f46c4748633dc9404c19765ee38b2d1d521285c25def59"],
  ["615f1e895c601a1d57dc40c641eabdf88c0d7aa1",207768,"09a925ea3736d7c5e86f5b884e0c909862d453f3236ecec48b130e637378a46a"],
  ["35568c5c90b241bf1ff0206f7a08b1c96860d506",54448,"4f7ce1b90338b89c4c5af4b5836d94d264a23c70884c44f255c07da94086b527"]
 ];
 for(let j=0;j<3;j++){const x=a.source_and_type_admissions[j],i=[2,3,4][j],t=m.build_order[i],z=expectedObjects[j];
  must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===t.public_type_audit.public_type_count&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits)&&eq(x.original_run,a.origin),"Exact admitted complete source/type/API "+i);
  must(eq(x.object,{git_blob:z[0],bytes:z[1],sha256:z[2]}),"Exact original admitted object "+i);
 }
 must(eq(a.source_and_type_admissions.map(x=>x.public_types),[5,1,1])&&eq(a.source_and_type_admissions.map(x=>x.ordered_source_audits.length),[5,1,1]),"Exact seven complete types and audits");
 const rejected=a.rejected_sources[0],untouched=a.uninvoked[0];
 must(rejected.index===0&&eq(rejected.source,m.build_order[0].source)&&rejected.status==="SOURCE_REJECTED"&&rejected.consumed===true&&rejected.admitted===false&&rejected.source.git_blob==="632b057b73ea69c1a96ca35df6de3664f65d1dd3","Old Trace consumed and unqualified");
 must(eq(untouched,a.source_dispositions[1])&&untouched.index===1&&untouched.status==="EXPLICIT_UNINVOKED"&&untouched.consumed===false&&untouched.source.git_blob==="1846e2aa5790f1e9002725ce1625bd09feff71b2","Unchanged ActualEntry explicitly uninvoked");
 const ids=[...new Set([...d.current1071.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1075_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1075"&&c.count===1075&&new Set(ids).size===1075&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1071.pin)&&c.prior_count===1071&&c.entered_native21_count===4&&eq(c.entered_native21,a.consumed)&&eq(c.native21_adoption,d.native21_adoption.pin)&&eq(c.native21_observation,a.observer_result)&&eq(c.native21_inventory,a.inventory)&&eq(c.native21_uninvoked,a.uninvoked)&&eq(c.native21_unresolved,[])&&eq(c.native21_no_source_entry,[])&&!ids.includes(untouched.source.git_blob),"Current1075 exact consumed union retains unentered ActualEntry");
 must(r.schema==="P196_NATIVE21_ROOT_ACTUAL_ADOPTION_RATIFICATION_V1"&&r.status==="ROOT_RATIFIED_ACTUAL159_CURRENT1075"&&eq([r.adoption,r.providers,r.current],[d.native21_adoption.pin,d.actual159.pin,d.current1075.pin]),"Exact Root ratification");
 must(eq(r.prior,{providers:d.actual156.pin,current:d.current1071.pin,adoption:d.native20_adoption.pin,ratification:d.native20_ratification.pin}),"Exact retained prior authority");
 must(eq(r.counts,{providers:159,current_consumed:1075,new_admissions:3,new_consumed:4,new_full_types:7,new_ordered_audits:7,total_object_bytes:83752408,new_object_bytes:752584})&&eq(r.uninvoked_sources,a.uninvoked)&&eq(r.rejected_sources,a.rejected_sources),"Exact ratified admitted rejected and uninvoked scope");
 must(eq(r.admitted,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object}))),"Exact ratified admission projection");
 for(const [x,y]of [["origin","origin"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(eq(a.observer,d.prior_observer.pin)&&eq(a.observer_plan,d.prior_observer_plan.pin)&&eq(a.observer_result,d.prior_observation.pin)&&eq(a.custody,d.prior_custody.pin),"Exact adopted original observer and custody");
 must(r.original_evidence_checkpoint===a.physical_checkpoint.commit&&eq(r.original_evidence_checkpoint_readback,d.prior_physical_readback.pin)&&eq(d.prior_member_readback.pin,a.binary_full_readback)&&eq(d.prior_member_readback.data.physical_stage_readback,d.prior_physical_readback.pin)&&eq(p.binary_full_readback,{prior156:old.binary_full_readback,native21:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_complete_adopter_results:1,current_original_job_log_requests:1,old_source_replays:0,old_driver_replays:0,old_original_endpoint_requests:0}),"Distinct exact current execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [20,19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual159,d.current1075,d.native21_adoption,d.native21_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function checkNative22Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o),ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native21_adoption.data,rat=d.native21_ratification.data,pPrior=d.actual156.data,pCurrent=d.actual159.data,cur=d.current1075.data;
recordNative21Authority(d,H,ck);
for(const[name,w]of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Held BaseSafety separate original source and type origins preserved",same(pCurrent.providers[129],pPrior.providers[129])&&pCurrent.providers[129].original_run.run_id===53143451248&&pCurrent.providers[129].imported_type_original_run.run_id===53157969285&&pCurrent.providers[129].source_consumption_delta===0);
const available=new Set(pCurrent.providers.map(p=>p.module)),byProvider=new Map(pCurrent.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All159 original imports remain closed",pCurrent.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
for(const x of d.targets){const a=x.API.data,p=x.peer.data,module=a.subject.module,ns=a.subject.namespace||module;
 ck(module+" explicit peer identity layout",["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout));
 const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
 for(const [kind,w] of Object.entries({source:x.source,driver:x.driver,API:x.API,peer:x.peer}))ck(module+" full "+kind+" bytes",same(H.textPin(w.raw),w.pin));
 ck(module+" exact API subject",same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin));
 ck(module+" complete source and driver texts",at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw);
 ck(module+" exact closed peer",["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&same(at(p,x.peer_findings_check.path),x.peer_findings_check.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin));
 ck(module+" fresh source identity",!cur.excluded_source_ids.includes(x.source.pin.git_blob)&&!available.has(module));
 const im=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck(module+" topological imports",im.every(i=>available.has(i)||sdk.includes(i)));
 ck(module+" driver imports only reviewed module",same([...x.driver.raw.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]));
 const audits=at(a,x.api_ordered_audits_path),sa=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]),da=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 ck(module+" exact ordered source and type audits",same(sa,audits)&&same(da,audits));
 ck(module+" no forbidden proof commands",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(x.source.raw+"\n"+x.driver.raw));
 ck(module+" complete public-type terms",a.public_types.every(t=>x.public_type_text_fields.every(k=>typeof t[k]==="string"&&t[k].length>0)));
 ck(module+" no structure-field target",a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length===0);
 for(const node of at(d.closures[x.key].data,x.closure_nodes_path)){const sel=bySelected.get(node.module),prior=byProvider.get(node.module);ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));}
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:159,copied_object_bytes:83752408,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current159 and1075",same(m.baseline.actual159,d.actual159.pin)&&same(m.baseline.native21_adoption,d.native21_adoption.pin)&&same(m.baseline.native21_ratification,d.native21_ratification.pin)&&same(m.current_consumption,{authority:d.current1075.pin,count:1075,excluded_source_ids:cur.excluded_source_ids}));
ck("Every inherited authority baseline field remains literal",Object.entries(d.prior_manifest.data.baseline).every(([k,v])=>same(m.baseline[k],v)));
ck("Fixed manifest selection is the exact requested packet order",same(m.build_order.map(t=>[t.module,t.source,t.public_type_audit.source,t.api,t.peer]),d.targets.map(t=>[t.API.data.subject.module,t.source.pin,t.driver.pin,t.API.pin,t.peer.pin])));
for(const [name,w] of Object.entries(d.primary))ck(name+" full artifact bytes",same(H.textPin(w.raw),w.pin));
for(const [name,inv] of Object.entries(d.text_inverses)){
 let f=inv.before_utf8,r=inv.after_utf8,ok=true;
 for(const e of inv.ordered_edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before){ok=false;break;}f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 ck(name+" whole forward",ok&&f===inv.after_utf8&&same(H.textPin(f),inv.after));
 ok=true;for(const e of [...inv.ordered_edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after){ok=false;break;}r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 ck(name+" whole inverse",ok&&r===inv.before_utf8&&same(H.textPin(r),inv.before));
}
const funcs=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},oldFns=funcs(d.controller_before.raw),newFns=funcs(d.primary.controller.raw);
const changed=["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"];
for(const name of Object.keys(oldFns))if(!changed.includes(name))ck("Literal inherited gate "+name,oldFns[name]===newFns[name]);
ck("Exactly inherited23 and identity/authority6 functions",Object.keys(oldFns).length===29&&Object.keys(oldFns).filter(k=>oldFns[k]===newFns[k]).length===23);
const ctl=d.primary.controller.raw;
ck("Exact frozen manifest constant",ctl.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)));
ck("Exact frozen counts constant",ctl.includes("EXPECTED_COUNTS="+JSON.stringify(expected)));
ck("Exact current1075 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1075"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current159 copy label",wf.includes("Copy159 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native22-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native22-controller.py"'));
ck("Always preserve current evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
const pub=d.primary.publisher.raw;
ck("Publisher flat release consumer preflight",pub.includes('Root release must satisfy the exact flat activation_guard consumer')&&pub.includes('Object.prototype.hasOwnProperty.call(release,k)'));
ck("Publisher stage parent and absent activation checks",pub.includes('x.name==="ACTIVATE.json"')&&pub.includes('stage_commit:head')&&pub.includes('parent_sha:head'));
ck("Publisher nonforced expected-head CAS",pub.includes("expected_sha:head")&&pub.includes("force:false"));
ck("Valid flat release accepted",d.flat_release_checks.flat_pass);
ck("Historical nested release rejected",d.flat_release_checks.nested_rejected);
ck("Missing release field rejected",d.flat_release_checks.missing_rejected);
ck("Wrong release workflow rejected",d.flat_release_checks.wrong_workflow_rejected);
for(const t of d.targets){for(const row of t.API.data.public_types){const ex=row.complete_imported_example||row.full_imported_example;ck(t.API.data.subject.module+" complete imported example "+row.index,typeof ex==="string"&&t.driver.raw.includes(ex));}}

ck("Complete fixed three priority selection",d.targets.length===3&&same(m.build_order.map(t=>t.source.git_blob),["a33c13f3bbfc9e8ad06f463e53ccf95de9cac552","1846e2aa5790f1e9002725ce1625bd09feff71b2","678b1b22b877a5b9346fedf92107d5d09971599d"]));
ck("Complete five types and five audits",m.counts.public_types===5&&m.counts.ordered_audits===5&&m.counts.source_bytes===18907&&m.counts.driver_bytes===2911);
const union=[...new Set(d.targets.flatMap(t=>at(d.closures[t.key].data,t.closure_nodes_path).map(n=>n.module)))].sort(),own=d.current_parent_qualification.data;
ck("Exact whole current owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&same(own.nodes.map(n=>n.module),union)&&same(own.counts,{project_modules:union.length,qualified:union.filter(n=>byProvider.has(n)).length,selected_fresh:3})&&own.nodes.every(n=>n.object===null?bySelected.has(n.module):byProvider.has(n.module)));
ck("Whole current owner document exact",same(H.textPin(d.current_parent_qualification.raw),d.current_parent_qualification.pin));
ck("Historical current1069 and actual155 comparisons frozen",ctl.includes('current19["count"] == 1069')&&ctl.includes('len(set(ids19)) == 1069')&&ctl.includes('len(providers20["providers"]) == 155')&&ctl.includes('sum(r["object"]["bytes"] for r in providers20["providers"]) == 82804432'));
ck("Historical current1066 and actual153 comparisons frozen",ctl.includes('current18["count"] == 1066')&&ctl.includes('len(set(ids18)) == 1066')&&ctl.includes('len(providers19["providers"]) == 153')&&ctl.includes('sum(r["object"]["bytes"] for r in providers19["providers"]) == 82245984'));
ck("Historical current1058 and actual145 comparisons frozen",ctl.includes('current17["count"] == 1058')&&ctl.includes('len(set(ids17)) == 1058')&&ctl.includes('len(providers18["providers"]) == 145')&&ctl.includes('providers18["counts"]["total_object_bytes"] == 79883880'));
ck("Historical current1053 and actual143 comparisons retained",ctl.includes('current16["count"] == 1053')&&ctl.includes('len(set(ids16)) == 1053')&&ctl.includes('len(providers17["providers"]) == 143')&&ctl.includes('providers17["counts"]["total_object_bytes"] == 79250792'));
ck("Historical Native19 zero uninvoked has no nonexistent index",!ctl.includes('adoption19["uninvoked"][0]')&&ctl.includes('ratification19["uninvoked_sources"] == []')&&ctl.includes('adoption19["uninvoked"] == adoption19["unresolved_sources"] == adoption19["no_source_entry"] == []'));
ck("Historical Native18 zero uninvoked stays literal",!ctl.includes('adoption18["uninvoked"][0]')&&ctl.includes('ratification18["uninvoked_sources"] == []'));
ck("Historical Native17 actual one-uninvoked scope retained",ctl.includes('ratification17["uninvoked_source"] == adoption17["uninvoked"][0]["source"]["git_blob"]'));
ck("Native20 explicit uninvoked consumer retained",ctl.includes('len(adoption20["uninvoked"]) == 1')&&ctl.includes('ratification20["uninvoked_sources"] == adoption20["uninvoked"]')&&ctl.includes('"c2d52d804dfb04275751cd47db49d3fdba660985" not in ids20'));
ck("Historical current1071 and actual156 comparisons frozen",ctl.includes('current20["count"] == 1071')&&ctl.includes('len(set(ids20)) == 1071')&&ctl.includes('len(providers21["providers"]) == 156')&&ctl.includes('sum(r["object"]["bytes"] for r in providers21["providers"]) == 82999824'));
ck("Native21 explicit uninvoked ActualEntry retained",ctl.includes('len(adoption21["uninvoked"]) == 1')&&ctl.includes('ratification21["uninvoked_sources"] == adoption21["uninvoked"]')&&ctl.includes('"1846e2aa5790f1e9002725ce1625bd09feff71b2" not in ids21'));
const ownAuthority=ctl.slice(ctl.indexOf('    adoption21 = '),ctl.indexOf('    available = {p["module"] for p in providers}'));
ck("Complete added authority block exact",ownAuthority===d.authority_block+"\n");
for(const[name,obj]of [["adoption21",ad],["current21",cur],["providers22",pCurrent],["ratification21",rat]]){
 const fields=[...new Set([...ownAuthority.matchAll(new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]","g"))].map(m=>m[1]))];
 for(const field of fields)ck("New authority reader existing exact field "+name+"."+field,Object.prototype.hasOwnProperty.call(obj,field));
 const re=new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]\\s*(?:==|is)\\s*(\"[^\"\\n]*\"|\\d+|True|False|\\[\\])(?=\\s*(?:and|,|\\n))","g");
 for(const v of ownAuthority.matchAll(re)){const expected=v[2]==="True"?true:v[2]==="False"?false:JSON.parse(v[2]);ck("New authority exact scalar consumer "+name+"."+v[1],same(obj[v[1]],expected));}
}
const eh=d.observer_error_history.data,oldad=d.native16_adoption.data;
ck("Native16 exact host-error record retained",eh.schema==="P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1"&&eh.status==="UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE"&&eh.first_invocation===1&&eh.native_or_original_replays===0&&same(eh.observer,oldad.observer)&&same(eh.plan,oldad.observer_plan)&&same(eh.input,oldad.observer_input));
ck("Native16 history distinct in current adoption and baseline",same(ad.prior_native16_observer_error_history,d.observer_error_history.pin)&&same(m.baseline.native16_observer_error_history,d.observer_error_history.pin)&&ad.prior_native16_observer_execution.first_invocation_completion==="NOT_ASSERTED");
ck("Runtime retains exact prior two and current one observer calls",ctl.includes('adoption16["actual_observer_invocations"] == 2')&&ctl.includes('ratification16["actual_observer_invocations"] == 2')&&ctl.includes('adoption17["actual_observer_invocations"] == 1')&&ctl.includes('"current_complete_observer_results": 1')&&ctl.includes('"prior_native16_observer_invocations": 2'));
ck("No alternate lowercase peer gate",!ctl.includes("TOP_LEVEL_LOWERCASE_API")&&ctl.includes('peer_identity["API"] == target["api"]'));
ck("All current peers use explicit subject source driver API",m.build_order.every(t=>t.peer_identity_layout==="SUBJECT"&&t.peer_findings_check.path.join(".")==="findings"&&same(t.peer_findings_check.expected,[])));
const findings=checks.filter(c=>!c.pass);
return{schema:"P196_NATIVE22_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
function reviewNative22Root(d,I,H){
 const r=checkNative22Packet(d,H),base=r.comparisons;
 const ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass});
 const eq=(name,a,b)=>ck(name,H.equal(a,b));
 for(const[name,w]of Object.entries(d.primary)){
  eq(name+" interface binding",I.subject[name],w.pin);
  eq(name+" entire inverse result",[d.text_inverses[name].after_utf8,d.text_inverses[name].after],[w.raw,w.pin]);
 }
 eq("entire prior controller",[d.text_inverses.controller.before_utf8,d.text_inverses.controller.before],[d.controller_before.raw,d.controller_before.pin]);
 eq("entire prior manifest",[d.text_inverses.manifest.before_utf8,d.text_inverses.manifest.before],[d.prior_manifest.raw,d.prior_manifest.pin]);
 const edits=d.text_inverses.controller.ordered_edits;
 eq("exact23 reversible changes",edits.length,23);
 eq("six lowercase identity edits",edits.slice(0,6).map(e=>[e.before,e.after]),Array.from({length:6},()=>["native21","native22"]));
 eq("eight uppercase identity edits",edits.slice(6,14).map(e=>[e.before,e.after]),Array.from({length:8},()=>["NATIVE21","NATIVE22"]));
 eq("copy label only",edits[14].before.replace("156","159"),edits[14].after);
 eq("manifest constant",edits[15].after,"MANIFEST_PIN="+JSON.stringify(d.primary.manifest.pin));
 const counts={copied_providers:159,copied_object_bytes:83752408,new_sources:3,source_bytes:18907,drivers:3,driver_bytes:2911,public_types:5,ordered_audits:5};
 eq("count constant",edits[16].after,"EXPECTED_COUNTS="+JSON.stringify(counts));
 eq("consumption constant",[edits[17].before,edits[17].after],["CURRENT_CONSUMED_COUNT=1071","CURRENT_CONSUMED_COUNT=1075"]);
 eq("historical current1071 fixed",edits[18].after,edits[18].before.replaceAll("CURRENT_CONSUMED_COUNT","1071"));
 eq("historical provider156 fixed",edits[19].after,edits[19].before.replace('EXPECTED_COUNTS["copied_providers"]',"156"));
 eq("historical object bytes fixed",edits[20].after,edits[20].before.replace('\n            EXPECTED_COUNTS["copied_object_bytes"]'," 82999824"));
 eq("only new complete authority block",edits[21].after,d.authority_block+"\n");
 eq("preserved copy-scope label",edits[22].after,edits[22].before.replace("156","159"));
 eq("counts",[I.counts,d.manifest.data.counts],[counts,counts]);
 const order=["P196.OriginalMotifEscapeTrace","P196.OriginalMotifActualEntryObstruction","P196.OriginalMotifDefectSignFlip"];
 eq("exact topological source order",[I.source_order,d.manifest.data.build_order.map(x=>x.module)],[order,order]);
 eq("Root peer status",I.root_peer_required.status,"CLOSED_COMPACT_FINITE196_NATIVE22_CONTROL");
 eq("Root peer subject",I.root_peer_required.subject,I.subject);eq("Root peer findings",I.root_peer_required.findings,[]);
 eq("release status",I.root_release_required.status,"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH");
 for(const k of ["controller","manifest","workflow"])eq("flat release "+k,I.root_release_required[k],d.primary[k].pin);
 eq("workflow path",I.workflow_path,d.manifest.data.workflow_path);eq("activation path",I.activation_path,d.manifest.data.activation_path);
 ck("only new activation trigger",d.primary.workflow.raw.includes("paths:\n      - "+I.activation_path)&&!d.primary.workflow.raw.includes("workflow_dispatch"));
 ck("running evidence retained",d.primary.workflow.raw.includes("cancel-in-progress: false"));
 ck("one original run/attempt",d.primary.workflow.raw.includes("github.run_attempt == 1 && github.run_number == 1"));
 ck("publisher has current entry and no old invocation",d.primary.publisher.raw.includes("async function activateFinite196Native22()")&&d.primary.publisher.raw.includes("automatic_retry_allowed:false")&&d.primary.publisher.raw.includes("prior_provider_compiler_invocations_authorized:0"));
 ck("publisher parses without invocation",typeof new Function("tools","store","load",d.primary.publisher.raw+";return activateFinite196Native22;")==="function");
 const prior=new Map(d.actual159.data.providers.map(p=>[p.module,p])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t]));
 for(const n of d.current_parent_qualification.data.nodes){
  const p=prior.get(n.module),t=selected.get(n.module);
  if(p)ck("whole qualified owner "+n.module,n.status==="EXACT_CURRENT159_QUALIFIED_PROVIDER"&&H.equal(n.source,p.source)&&H.equal(n.object,p.object)&&H.equal(n.imports,p.imports));
  else ck("whole fresh owner "+n.module,!!t&&n.object===null&&H.equal(n.source,t.source.pin)&&H.equal(n.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/))));
 }
 eq("38 unique whole owners",[d.current_parent_qualification.data.nodes.length,new Set(d.current_parent_qualification.data.nodes.map(x=>x.module)).size],[38,38]);
 eq("35 admitted and3 fresh",[d.current_parent_qualification.data.nodes.filter(x=>x.object!==null).length,d.current_parent_qualification.data.nodes.filter(x=>x.object===null).length],[35,3]);
 for(const[i,t]of d.targets.entries()){
  const m=d.manifest.data.build_order[i],a=t.API.data;
  eq(t.key+" exact complete tuple",[m.index,m.source,m.public_type_audit.source,m.api,m.peer],[i,t.source.pin,t.driver.pin,t.API.pin,t.peer.pin]);
  eq(t.key+" original imports",m.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)));
  eq(t.key+" full type count",m.public_type_audit.public_type_count,a.public_types.length);
  eq(t.key+" exact API paths",[m.api_source_text_path,m.api_driver_text_path,m.api_ordered_audits_path],[t.api_source_text_path,t.api_driver_text_path,t.api_ordered_audits_path]);
  eq(t.key+" closed peer consumer",[m.peer_status,m.peer_identity_layout,m.peer_findings_check],[t.peer.data.status,"SUBJECT",{path:["findings"],expected:[]}]);
  const w=d.closures[t.key];eq(t.key+" whole closure identity",H.textPin(w.raw),w.pin);eq(t.key+" complete closure binding",w.pin,t.closure);
 }
 for(const parent of d.targets[1].API.data.current_parent_bindings){
  const t=selected.get(parent.module),p=prior.get(parent.module);
  if(t)eq("consumer current fresh parent "+parent.module,[parent.source,parent.driver,parent.API,parent.peer],[t.source.pin,t.driver.pin,t.API.pin,t.peer.pin]);
  else ck("consumer admitted parent "+parent.module,!!p&&H.equal(parent.source,p.source)&&H.equal(parent.driver,p.driver)&&H.equal(parent.API,p.source_API)&&H.equal(parent.peer,p.source_peer)&&H.equal(parent.object,p.object));
 }
 eq("uninvoked consumer remains literal",d.targets[1].source.pin,d.native21_adoption.data.uninvoked[0].source);
 ck("consumer remains fresh",!d.current1075.data.excluded_source_ids.includes(d.targets[1].source.pin.git_blob));
 ck("rejected632b excluded",d.current1075.data.excluded_source_ids.includes("632b057b73ea69c1a96ca35df6de3664f65d1dd3")&&d.targets.every(t=>t.source.pin.git_blob!=="632b057b73ea69c1a96ca35df6de3664f65d1dd3"));
 eq("original Native21 accounting",d.native21_ratification.data.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_complete_adopter_results:1,current_original_job_log_requests:1,old_source_replays:0,old_driver_replays:0,old_original_endpoint_requests:0});
 r.schema="P196_NATIVE22_ROOT_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";r.independent_root_checks=r.comparisons-base;return r;
}
