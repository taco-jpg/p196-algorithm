function checkFourteenBoundaryAcceptedUnionControls(I,H){
const checks=[],C=x=>Array.isArray(x)?x.map(C):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x,E=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b)),L=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
const test=(name,ok)=>{checks.push({name,pass:!!ok});},J=k=>JSON.parse(I.f[k].body),P=k=>I.f[k].pin;
function textPatch(b,ops,rev){for(const o of rev?[...ops].reverse():ops){let a=rev?o.after:o.before,z=rev?o.before:o.after;if(b.split(a).length!==2)throw Error("unique span "+o.label);b=b.replace(a,z);}return b;}
function metaPatch(b,ops,rev){let d=JSON.parse(b);for(const q of rev?[...ops].reverse():ops){const o=rev?{...q,op:q.op==="add"?"remove":q.op==="remove"?"add":q.op,before:q.after,after:q.before}:q;let p=d;for(const k of o.path.slice(0,-1))p=p[k];const k=o.path.at(-1),v=o.path.length?p[k]:d;
if(o.op==="order"){if(!L(Object.keys(v),o.before))throw Error("order");const n=Object.fromEntries(o.after.map(x=>[x,v[x]]));if(o.path.length)p[k]=n;else d=n;}
else if(o.op==="add"){if(Array.isArray(p))p.splice(k,0,copy(o.after));else{if(Object.hasOwn(p,k))throw Error("add");const es=Object.entries(p);es.splice(o.insert_at,0,[k,copy(o.after)]);for(const x of Object.keys(p))delete p[x];Object.assign(p,Object.fromEntries(es));}}
else{if(!E(v,o.before))throw Error("preimage");if(o.op==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}else p[k]=copy(o.after);}}
return JSON.stringify(d,null,2)+"\n";}


const seenInputs=new Set();for(const k of Object.keys(I.f)){if(!seenInputs.has(P(k).git_blob_sha1)){test("whole current input "+k,E(H.fingerprint(I.f[k].body),P(k)));seenInputs.add(P(k).git_blob_sha1);}}
const d=J("delta"),S=I.spec,O=I.oldSpec,N=S.provider_counts,B=O.provider_counts,T=I.target;
for(const kind of["runner","workflow"]){const gs=d[kind].groups;test(kind+" exact group count",gs.length===(kind==="runner"?18:10));for(const g of gs)test(kind+" unique context "+g.label,I.f["old_"+kind].body.split(g.before).length===2&&I.f[kind].body.split(g.after).length===2);test(kind+" complete forward",textPatch(I.f["old_"+kind].body,gs,false)===I.f[kind].body);test(kind+" complete inverse",textPatch(I.f[kind].body,gs,true)===I.f["old_"+kind].body);}
test("four current nonroot metadata maps",L(d.metadata.map(x=>x.name),["identities","manifest","template","closure"]));
for(const row of d.metadata){test(row.name+" exact metadata pins",E(row.before,P("old_"+row.name))&&E(row.after,P(row.name)));test(row.name+" complete forward",metaPatch(I.f["old_"+row.name].body,row.operations,false)===I.f[row.name].body);test(row.name+" complete inverse",metaPatch(I.f[row.name].body,row.operations,true)===I.f["old_"+row.name].body);test(row.name+" no root replacement",row.operations.every(x=>x.op==="order"||x.path.length>0));}
test("current exact operation counts",d.metadata.reduce((s,x)=>s+x.operations.length,0)===I.metadataOperations&&d.metadata.reduce((s,x)=>s+x.property_order_operations,0)===I.metadataOrders);
const m=J("manifest"),om=J("old_manifest"),ids=J("identities"),oi=J("old_identities"),hm=J("head_manifest"),hi=J("head_identities"),cl=J("closure"),t=J("template"),ot=J("old_template"),ins=J("installation");
const a=J("addon"),ad=J("admission"),ha=J("head_addon"),had=J("head_admission"),peer=J("source_peer"),op=J("old_control_peer"),hp=J("head_control_peer");
const oldNames=new Set(om.objects.map(x=>x.module)),oldIdNames=new Set(oi.objects.map(x=>x.module)),extra=hm.objects.filter(x=>!oldNames.has(x.module)),extraNames=new Set(extra.map(x=>x.module)),newIds=hi.objects.filter(x=>extraNames.has(x.module)&&!oldIdNames.has(x.module));
test("exact241 provider and257 identity counts",m.objects.length===241&&ids.objects.length===257&&new Set(m.objects.map(x=>x.module)).size===241&&new Set(ids.objects.map(x=>x.module)).size===257);
test("all186 baseline provider records literal",L(m.objects.slice(0,186),om.objects)&&om.objects.length===186);
test("all249 baseline identity records literal",L(ids.objects.slice(0,249),oi.objects)&&oi.objects.length===249);
test("exact accepted210 secondary graph",hm.objects.length===210&&hi.objects.length===227&&extra.length===53&&newIds.length===6);
for(const row of extra)test("literal accepted added provider "+row.module,L(m.objects.find(x=>x.module===row.module),row));
for(const row of newIds)test("literal accepted added identity "+row.module,L(ids.objects.find(x=>x.module===row.module),row));
const shared=hm.objects.filter(x=>oldNames.has(x.module));
test("157 shared raw identities and imports agree",shared.length===157&&shared.every(x=>{const y=om.objects.find(z=>z.module===x.module);return["bytes","sha256","git_blob_sha1","permissions"].every(k=>x.expected_object[k]===y.expected_object[k])&&L(hm.accepted_imports[x.module],om.accepted_imports[x.module]);}));
test("literal53 provider append order",L(m.objects.slice(186,239),extra));
test("literal six identity append order",L(ids.objects.slice(249,255),newIds));
test("all donor import edges literal",Object.entries(om.accepted_imports).every(([k,v])=>L(m.accepted_imports[k],v)));
test("all additional import edges literal",extra.every(x=>L(m.accepted_imports[x.module],hm.accepted_imports[x.module])));
test("all five archive records literal across both donors",Object.keys(m.archives).length===5&&L(m.archives,om.archives)&&L(m.archives,hm.archives));
for(const x of[{name:"primary",A:ad,a,adKey:"admission",addKey:"addon",partKey:"parts_metadata",module:"Actual196FirstHitElevenFourteenThirdCore",parts:7,bytes:1313144,providerIndex:240,idIndex:256},{name:"secondary",A:had,a:ha,adKey:"head_admission",addKey:"head_addon",partKey:"head_parts_metadata",module:"OneEightLow111FirstHitHeadElevenSmallPrefixCore",parts:10,bytes:1808952,providerIndex:239,idIndex:255}]){
 const row=m.objects[x.providerIndex],id=ids.objects[x.idIndex],A=x.A,b=x.a,pd=J(x.partKey),dr=JSON.parse(pd.whole_directory_response);
 test(x.name+" exact actual admission",A.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&A.actual.conclusion==="success"&&A.actual.run_attempt===1&&A.module===x.module&&b.module===x.module);
 test(x.name+" exact metadata authority",["bytes","sha256","git_blob_sha1"].every(k=>b.admission[k]===P(x.adKey)[k]));
 test(x.name+" actual raw object",row.module===x.module&&id.module===x.module&&id.bytes===x.bytes&&A.object.permissions===420&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===A.object[k]&&id[k]===A.object[k])&&["bytes","sha256","git_blob_sha1"].every(k=>b.expected_object[k]===A.object[k]));
 test(x.name+" source origin exact",L(row.original_source,b.source)&&["bytes","sha256","git_blob_sha1"].every(k=>A.source[k]===b.source[k]));
 test(x.name+" ordered published parts",row.encoding==="base64"&&row.parts.length===x.parts&&row.parts.every((r,i)=>L(Object.fromEntries(Object.entries(r).filter(([k])=>k!=="commit")),b.parts[i])&&r.order===i+1&&r.commit===b.admission.commit));
 test(x.name+" full directory metadata join",dr.length===x.parts&&row.parts.every(r=>dr.some(z=>z.path===r.path&&z.sha===r.git_blob_sha1&&z.size===r.bytes&&z.type==="file"))&&pd.encoded_payload_reads===0&&pd.raw_object_reads===0);
 test(x.name+" imports match accepted addon",L(m.accepted_imports[x.module],b.imports));
 test(x.name+" admission not provider execution",id.original_native_permissions===420&&id.current_destination_written===false&&row.provenance.provider_compile===0&&row.provenance.provider_replay===0&&row.provenance.payload_read_here===false);
}
test("actual primary controls bound",op.current_comparisons===194&&op.current_assessments===14&&["bytes","sha256","git_blob_sha1"].every(k=>ad.control_peer[k]===P("old_control_peer")[k])&&["runner","workflow","template","manifest","identities","closure"].every(k=>E(op.candidate[k],P("old_"+k))));
test("actual secondary controls bound",hp.current_comparisons===84&&hp.current_assessments===12&&["bytes","sha256","git_blob_sha1"].every(k=>had.control_peer[k]===P("head_control_peer")[k])&&E(hp.manifest,P("head_manifest"))&&E(hp.identities,P("head_identities")));
test("same exact selected two direct imports",L(T.source_imports,[a.module,ha.module]));
test("current counts in all operative metadata",L(t.expected_provider_counts,N)&&L(cl.counts,N)&&L(m.selected_provider_counts,N)&&N.providers===241&&N.historical_identities===257);
test("191 existing Git parts and158 archive members",m.objects.reduce((s,x)=>s+x.parts.length,0)===191&&m.objects.filter(x=>x.encoding==="archive-member").length===158);
test("197409976 exact decoded bytes and fixed archive bytes",m.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===197409976&&Object.values(m.archives).reduce((s,x)=>s+x.bytes,0)===30136147);
test("all selected expected identities exact",m.objects.every(x=>{const q=ids.objects.find(y=>y.module===x.module);return q&&q.binding_match===true&&q.symlink===false&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>q[k]===x.expected_object[k]);}));
const graph={...m.accepted_imports,[S.module]:T.source_imports},visited=new Set(),active=new Set();let bad=false;
function walk(k){if(k==="Std")return;if(active.has(k)||!graph[k]){bad=true;return;}if(visited.has(k))return;active.add(k);graph[k].forEach(walk);active.delete(k);visited.add(k);}walk(S.module);
test("exact minimal241 plus target graph",!bad&&visited.size===242&&cl.topological_order.length===241&&cl.topological_order.every(k=>visited.has(k))&&L(cl.graph,graph));
const pos=new Map(cl.topological_order.map((k,i)=>[k,i]));
test("all restoration dependencies earlier",cl.topological_order.every(k=>graph[k].every(x=>x==="Std"||pos.has(x)&&pos.get(x)<pos.get(k))));
test("no target object or unresolved imports",!ids.objects.some(x=>x.module===S.module)&&!m.objects.some(x=>x.module===S.module)&&!Object.hasOwn(m.accepted_imports,S.module)&&m.complete===true&&m.unresolved.length===0&&cl.current_authority===null);
test("all old and extra providers needed",om.objects.every(x=>visited.has(x.module))&&extra.every(x=>visited.has(x.module))&&L(cl.external,["Std"]));
const r=I.f.runner.body,orr=I.f.old_runner.body,wf=I.f.workflow.body,ow=I.f.old_workflow.body,line=(b,p)=>b.split("\n").find(x=>x.startsWith(p));
test("fixed ten JSON map unchanged",line(r,"FIXED_HISTORICAL_JSON_OBJECTS = ")===line(orr,"FIXED_HISTORICAL_JSON_OBJECTS = "));
const fm=J("fixed_json_map").modules;
test("exact ten historical JSON records unchanged",Object.keys(fm).length===10&&L(m.objects.filter(x=>x.encoding==="json-zlib-base64-file"),om.objects.filter(x=>x.encoding==="json-zlib-base64-file"))&&E(m.objects.filter(x=>x.encoding==="json-zlib-base64-file").map(x=>x.module).sort(),Object.keys(fm).sort()));
const dec=b=>b.slice(b.indexOf("def decode_fixed_historical_json("),b.indexOf("def validate_closed_manifest("));
test("entire admitted fixed JSON decoder unchanged",dec(r)===dec(orr)&&dec(r).includes("decompressobj")&&dec(r).includes("eof"));
test("no new standard or generic decoder allowance",L(T.provider_scope.standard_runtime_roots,["Std"])&&!Object.values(m.accepted_imports).some(xs=>xs.includes("Lean.PrivateName"))&&line(r,"ORIGINAL_ACCEPTED_ARCHIVES = ")===line(orr,"ORIGINAL_ACCEPTED_ARCHIVES = "));
test("sole target exact text",line(r,"TARGETS = ")==="TARGETS = json.loads("+JSON.stringify(JSON.stringify([T]))+")");
test("exact restoration order text",L(JSON.parse(line(r,"SELECTED_PROVIDERS = ").slice("SELECTED_PROVIDERS = ".length)),cl.topological_order));
const cmds=b=>b.split("\n").filter(x=>/^#(?:check|print|eval)\b/.test(x)),imports=b=>b.split("\n").filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim()),queries=ls=>ls.map(x=>{const q=x.match(/^#(check|print axioms) (.+)$/);return[q[1]==="check"?"check":"axioms",q[2]];});
test("six source commands and query resolution",L(cmds(I.f.source.body),T.source_commands)&&T.source_commands.length===6&&L(queries(T.source_commands),T.source_queries)&&I.f.source.body.includes("namespace "+S.namespace+"\n"));
test("six audit commands and query resolution",L(cmds(I.f.audit.body),T.audit_commands)&&T.audit_commands.length===6&&L(queries(T.audit_commands),T.audit_queries)&&I.f.audit.body.includes("namespace "+S.audit_namespace+"\n"));
test("exact reviewed source imports",L(imports(I.f.source.body),T.source_imports));
test("audit sole exact target import",L(imports(I.f.audit.body),[S.module])&&L(T.audit_imports,[S.module]));
test("five public Prop definitions and three endpoints",I.f.source.body.split("\n").filter(x=>/^def /.test(x)).length===5&&I.f.source.body.split("\n").filter(x=>/^theorem /.test(x)).length===3&&T.definition_declarations===5&&T.predicate_declarations===5&&T.public_theorem_declarations===3);
test("three complete literal declarations",I.f.audit.body.split("\n").filter(x=>/^theorem /.test(x)).length===3&&T.literal_declarations===3);
test("genuine Root204/18 unchanged full9/7/0",peer.current_comparisons===204&&peer.mathematical_assessments===18&&E(peer.source,P("source"))&&E(peer.full_literal_audit,P("audit"))&&L(peer.interfaces.map(x=>x.arity),[9,7,0]));
const pub=J("source_publication_metadata"),sd=JSON.parse(pub.source_directory_response),rd=JSON.parse(pub.root_directory_response);
test("exact immutable publication alias metadata",pub.commit==="4d5f5ebc771fb00b21133ac7f7e06554db4dd539"&&["source","audit"].every(k=>sd.some(x=>x.path===T[k+"_origin"].path&&x.sha===P(k).git_blob_sha1&&x.size===P(k).bytes))&&rd.some(x=>x.path===T.source_review_origin.path&&x.sha===P("source_peer").git_blob_sha1&&x.size===P("source_peer").bytes));
for(const[k,field]of[["source","source_origin"],["audit","audit_origin"],["source_peer","source_review_origin"]])test(k+" current immutable origin",T[field].commit===pub.commit&&T[field].blob_sha===P(k).git_blob_sha1&&T[field].whole_read===true&&E(ins[k==="source_peer"?"source_peer_origin":field],T[field]));
test("three gates unchanged",L(t.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&L(t.required_leaf_actions,ot.required_leaf_actions)&&L(T.required_leaf_stage_order,t.required_leaf_actions));
test("same exact resource envelope",L(t.limits,ot.limits)&&t.runner_budget_seconds===ot.runner_budget_seconds&&t.runner_budget_seconds===750);
test("all standard pins unchanged",P("standard").git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&t.standard_pins_sha256===P("standard").sha256);
test("workflow security and serial group unchanged",wf.slice(wf.indexOf("permissions:"),wf.indexOf("jobs:"))===ow.slice(ow.indexOf("permissions:"),ow.indexOf("jobs:"))&&L(wf.split("\n").filter(x=>x.includes("timeout-minutes:")),ow.split("\n").filter(x=>x.includes("timeout-minutes:"))));
test("workflow and runner hash pins exact",t.approved_runner_sha256===P("runner").sha256&&t.approved_workflow_sha256===P("workflow").sha256&&wf.split(P("runner").sha256).length===3);
test("executing workflow identity retained",r.includes('"/'+S.workflow+'@refs/heads/main"')&&t.workflow_path===S.workflow&&wf.includes('workflow=fetch("'+S.workflow+'"'));
test("source-hash activation and permanent claim exact",t.activation_path===S.root+"/activations/"+P("source").sha256+".json"&&wf.includes(t.activation_path)&&t.claim_path.endsWith("/"+P("source").sha256+".json")&&ins.operative_activation_path===t.activation_path&&ins.required_fresh_files.some(x=>x.path===t.activation_path));
test("all current manifest custody hashes exact",E(t.closed_manifest,P("manifest"))&&E(t.complete_historical_identities,P("identities"))&&E(t.exact_selected_closure,P("closure"))&&L(t.closed_manifest_pin,[P("manifest").bytes,P("manifest").sha256])&&t.physical_custody_sha256===P("identities").sha256);
test("source authority and old qualification retained",E(t.current_source_authority.source,P("source"))&&E(t.current_source_authority.audit,P("audit"))&&E(t.current_source_authority.source_peer,P("source_peer"))&&L(t.current_source_authority.public_arities,[9,7,0])&&t.current_source_authority.source_status==="GENUINE_CURRENT_SOURCE_REVIEW_PASSED_NATIVE_PENDING"&&!!t.current_source_authority.immutable_peer_parent_pending_qualification);
test("both actual parent objects bound in template",E(t.current_admitted_parent.admission,P("admission"))&&E(t.current_secondary_admitted_parent.admission,P("head_admission"))&&t.current_admitted_parent.charged_to_current_target===false&&t.current_secondary_admitted_parent.charged_to_current_target===false);
test("baseline actual source and once-counted charge",E(t.executed_control_baseline.actual,ad.actual)&&E(t.executed_control_baseline.admission,P("admission"))&&t.executed_control_baseline.whole_seconds_already_counted_once==="36.965787143"&&ad.whole_runner_seconds==="36.965787143");
test("fresh authority stays disabled",t.enabled===false&&T.enabled===false&&m.activation_enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","operative_ledger","prior_accounting","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"].every(k=>t[k]===null));
test("ten complete required physical aliases",ins.files.length===10&&ins.files.every(x=>x.required===true&&x.whole_read===true));
for(const k of["runner","workflow","template","identities","manifest","closure","source","audit","source_peer","standard"])test("exact physical alias "+k,ins.files.some(x=>x.kind===k&&E(x.pin,P(k))));
test("fresh installation and execution fields null",["preparation_commit","actual_head","owner_authorization","activation","ledger","current_review_body"].every(k=>ins[k]===null)&&ins.required_fresh_files.every(x=>x.pin===null));
test("no current native provider or ref action",ins.native_calls===0&&ins.provider_calls===0&&ins.ref_mutations===0&&d.provider_execution===0&&d.native===0&&d.ref_mutations===0&&d.semantic_guard_change===null);
return{schema:"p196-fourteen-boundary-current-author-control-checks-v1",checks,current_comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,unique_inputs:seenInputs.size,metadata_operations:I.metadataOperations,property_order_operations:I.metadataOrders,scope:"Current accepted two-parent union, exact source authority and disabled control deltas only. No old source/provider/native suite."};
}
