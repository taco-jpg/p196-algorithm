function reviewMinimalTerminal215(I,H) {
 const rows=[]; const j=k=>JSON.parse(I[k].text); const txt=k=>I[k].text;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(p,q)=>p&&q&&p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===q.git_blob_sha1;
 const check=(name,test,detail)=>{let pass=false,error;try{pass=typeof test==="function"?!!test():!!test;}catch(e){error=String(e);}rows.push({name,pass,...(error?{error}:{}),...(detail?{detail}: {})});return pass;};
 const count=(s,t)=>t?s.split(t).length-1:0,copy=v=>JSON.parse(JSON.stringify(v));
 const delta=j("delta"),r=txt("runner"),oldr=txt("old_runner"),w=txt("workflow"),oldw=txt("old_workflow");
 const module="OneEightLow111FirstHitHeadElevenMinimalTerminalCore",parent="OneEightLow111FirstHitHeadElevenZeroDepartureCore";
 const root="research/checkpoints/first-hit-head-eleven-minimal-terminal-owner-verification";
 const wf=".github/workflows/p196-owner-first-hit-head-eleven-minimal-terminal.yml";
 for(const [k,v] of Object.entries(I))check("whole exact input "+k,()=>pin(H.fingerprint(v.text),v.pin));
 function stringDelta(kind) {
   const before=txt("old_"+kind),after=txt(kind),groups=delta[kind].groups;
   check(kind+" declared pins",()=>pin(delta[kind].before,I["old_"+kind].pin)&&pin(delta[kind].after,I[kind].pin));
   let cur=before;
   for(const g of groups) {const n=count(cur,g.before);check(kind+" unique forward context "+g.label,n===1);if(n===1)cur=cur.replace(g.before,g.after);}
   check(kind+" complete forward byte equality",cur===after);
   cur=after;
   for(const g of [...groups].reverse()){const n=count(cur,g.after);check(kind+" unique inverse context "+g.label,n===1);if(n===1)cur=cur.replace(g.after,g.before);}
   check(kind+" complete inverse byte equality",cur===before);
 }
 stringDelta("runner"); stringDelta("workflow");
 function applyOne(doc,op,inverse) {
  const path=op.path;if(!Array.isArray(path)||path.length===0)throw Error("root operation prohibited");
  const kind=inverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;
  const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
  let owner=doc;for(const k of path.slice(0,-1)){if(!Object.hasOwn(owner,k))throw Error("missing parent "+path);owner=owner[k];}
  const key=path[path.length-1],has=Object.hasOwn(owner,key);
  if(kind!=="add"&&(!has||!eq(owner[key],before)))throw Error("wrong old value "+path);
  if(kind==="replace"){owner[key]=copy(after);return doc;}
  if(Array.isArray(owner)){
    const n=Number(key);if(!Number.isInteger(n)||n<0||n>(kind==="add"?owner.length:owner.length-1))throw Error("array index");
    if(kind==="remove")owner.splice(n,1);else owner.splice(n,0,copy(after));return doc;
  }
  const entries=Object.entries(owner);
  if(kind==="remove"){const pos=entries.findIndex(e=>e[0]===String(key));if(op.insert_at!==undefined&&pos!==op.insert_at)throw Error("remove order");entries.splice(pos,1);}
  else {if(has||!Number.isInteger(op.insert_at)||op.insert_at<0||op.insert_at>entries.length)throw Error("add order");entries.splice(op.insert_at,0,[String(key),copy(after)]);}
  const replacement=Object.fromEntries(entries);
  if(path.length===1)return replacement;
  let p=doc;for(const k of path.slice(0,-2))p=p[k];p[path[path.length-2]]=replacement;return doc;
 }
 for(const m of delta.metadata){
  check("metadata "+m.name+" exact pins",()=>pin(m.before,I["old_"+m.name].pin)&&pin(m.after,I[m.name].pin));
  check("metadata "+m.name+" field operations only",()=>m.operations.length===m.operation_count&&m.property_order_operations===0&&m.root_value_replacements===0&&m.operations.every(o=>["add","remove","replace"].includes(o.op)&&o.path.length>0));
  check("metadata "+m.name+" complete forward bytes",()=>{let o=j("old_"+m.name);for(const x of m.operations)o=applyOne(o,x,false);return JSON.stringify(o,null,2)+"\n"===txt(m.name);});
  check("metadata "+m.name+" complete inverse bytes",()=>{let o=j(m.name);for(const x of [...m.operations].reverse())o=applyOne(o,x,true);return JSON.stringify(o,null,2)+"\n"===txt("old_"+m.name);});
 }
 check("18 runner / 10 workflow / 5 documents / 770 field operations",()=>delta.runner.groups.length===18&&delta.workflow.groups.length===10&&delta.metadata.length===5&&delta.metadata.reduce((s,m)=>s+m.operations.length,0)===770);
 const pyTargets=s=>JSON.parse(JSON.parse(s.match(/^TARGETS = json\.loads\((.*)\)$/m)[1]));
 const targets=pyTargets(r),target=targets[0];
 check("Python-safe literal JSON load, exactly one target",()=>targets.length===1&&target.module===module&&r.match(/^TARGETS = /gm).length===1);
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]),oldSelected=JSON.parse(oldr.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]);
 const man=j("manifest"),oldMan=j("old_manifest"),ids=j("identities"),oldIds=j("old_identities"),closure=j("closure"),temp=j("template"),inst=j("installation"),addon=j("addon"),admit=j("admission"),peer=j("source_peer"),join=j("parent_join");
 const newRow=man.objects.find(x=>x.module===parent),newId=ids.objects.find(x=>x.module===parent);
 check("selected providers literal append of admitted parent",()=>eq(selected,[...oldSelected,parent])&&selected.length===215&&new Set(selected).size===215&&!selected.includes(module));
 check("all 214 original provider records literally retained",()=>eq(man.objects.slice(0,-1),oldMan.objects)&&man.objects.length===215&&man.objects.at(-1).module===parent);
 check("all 231 original identity records literally retained",()=>eq(ids.objects.slice(0,-1),oldIds.objects)&&ids.objects.length===232&&ids.objects.at(-1).module===parent);
 check("all original accepted graph edges retained",()=>Object.entries(oldMan.accepted_imports).every(([k,v])=>eq(man.accepted_imports[k],v))&&Object.keys(man.accepted_imports).length===215);
 check("parent imports equal actual addon",()=>eq(man.accepted_imports[parent],addon.imports)&&eq(target.source_imports,[parent]));
 check("all five exact archive specifications unchanged",()=>eq(man.archives,oldMan.archives)&&Object.keys(man.archives).length===5);
 check("all 157 original archive member rows unchanged",()=>eq(man.objects.filter(x=>x.encoding==="archive-member"),oldMan.objects.filter(x=>x.encoding==="archive-member"))&&man.objects.filter(x=>x.encoding==="archive-member").length===157);
 check("58 Git objects and 165 parts counted without payload access",()=>man.objects.filter(x=>x.encoding!=="archive-member").length===58&&man.objects.reduce((n,x)=>n+x.parts.length,0)===165);
 check("exact decoded raw total 166550736",()=>man.objects.reduce((s,x)=>s+ids.objects.find(y=>y.module===x.module).bytes,0)===166550736);
 check("new admitted raw triple and permissions",()=>["bytes","sha256","git_blob_sha1"].every(k=>newRow.expected_object[k]===addon.expected_object[k]&&newId[k]===admit.object[k]&&addon.expected_object[k]===admit.object[k])&&newId.permissions===420&&newRow.expected_object.permissions===420&&admit.object.permissions===420);
 check("new object 1442344 bytes and eight original parts",()=>newId.bytes===1442344&&newRow.parts.length===8&&eq(newRow.parts.map(({commit,...p})=>p),addon.parts)&&newRow.parts.every(p=>p.commit===addon.admission.commit));
 check("new object provenance exact current admission/addon",()=>pin(newRow.admission,I.admission.pin)&&pin(newRow.provenance.original_provider_addon,I.addon.pin)&&eq(newRow.original_source,admit.source)&&pin(newId.original_native_authority,I.admission.pin));
 check("actual donor success and first attempt",()=>admit.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&admit.actual.run_id===52923844100&&admit.actual.job_id===163850146772&&admit.actual.head==="0845c29ae93452aafcedfb7a27d949b5629200f7"&&admit.actual.run_attempt===1&&admit.actual.conclusion==="success");
 check("actual donor source and focused repair authority bound",()=>pin(admit.source,join.current_parent_source)&&admit.source.git_blob_sha1===pyTargets(oldr)[0].source_git_sha1&&eq(pyTargets(oldr)[0].source_pin,[admit.source.bytes,admit.source.sha256])&&pin(join.current_parent_source_repair_peer,I.parent_repair_source_peer.pin)&&pin(join.exact_two_private_body_delta,I.parent_repair_delta.pin)&&pin(join.current_actual_parent_admission,I.admission.pin));
 check("donor genuine controls match inherited seven bodies",()=>["runner","workflow","template","identities","manifest","closure","installation"].every(k=>pin(j("old_control_peer").controls[k],I["old_"+k].pin)));
 check("donor old failed/success costs retained separately",()=>join.parent_historical_failure_once_seconds==="65.880876874"&&join.current_parent_success_once_seconds==="185.896258632"&&join.new_target_charge==="0"&&temp.current_target_attempt_status==="DISABLED_SINGLE_NEW_SOURCE_NOT_ENTERED");

 const pm=j("parts_metadata"),dir=JSON.parse(pm.whole_directory_response);
 check("eight exact part directory leaves bound",()=>dir.length===8&&pm.observed_count===8&&eq(pm.matched_ordered_parts,addon.parts)&&addon.parts.every(p=>{const a=dir.find(q=>q.path===p.path);return a&&a.sha===p.git_blob_sha1&&a.size===p.bytes&&a.type==="file";}));
 check("part publication exact metadata-only route",()=>pm.publication===addon.admission.commit&&newRow.parts.every(x=>x.commit===pm.publication)&&pm.part_payload_reads===0);
 const visited=new Set(),active=new Set(),order=[];
 function walk(n){if(n==="Std"||n==="Lean.PrivateName")return;if(active.has(n))throw Error("cycle");if(visited.has(n))return;active.add(n);const deps=n===module?target.source_imports:man.accepted_imports[n];if(!Array.isArray(deps))throw Error("missing edge "+n);for(const d of deps)walk(d);active.delete(n);visited.add(n);order.push(n);}
 check("exact reachable cone, no missing cyclic or surplus provider",()=>{walk(module);return visited.size===216&&selected.every(n=>visited.has(n));});
 check("closure graph/topology agree with actual import graph",()=>closure.target===module&&eq(closure.direct_imports,target.source_imports)&&Object.keys(closure.graph).length===216&&selected.every(n=>eq(closure.graph[n],man.accepted_imports[n]))&&eq(closure.graph[module],target.source_imports)&&closure.topological_order.length===215&&new Set(closure.topological_order).size===215&&selected.every(n=>closure.topological_order.includes(n)&&man.accepted_imports[n].every(d=>d==="Std"||d==="Lean.PrivateName"||closure.topological_order.indexOf(d)<closure.topological_order.indexOf(n))));
 check("closure counts agree in manifest and installation",()=>eq(closure.counts,man.selected_provider_counts)&&eq(closure.counts,inst.counts)&&closure.counts.providers===215&&closure.counts.historical_identities===232&&closure.counts.git_carrier_parts===165&&closure.counts.archive_object_members===157&&closure.counts.archives===5&&closure.counts.archive_download_bytes===30136147);
 check("only Std and protected PrivateName external roots",()=>eq(closure.external,["Std","Lean.PrivateName"])&&Object.entries(man.accepted_imports).filter(([n,ds])=>ds.includes("Lean.PrivateName")).map(([n])=>n).every(n=>["OneEightLow111FirstHitHeadElevenZeroRunAncestryCore","OneEightLow111FirstHitHeadElevenZeroRunLateCore"].includes(n)));
 check("source exact unchanged reviewed pin",()=>eq(target.source_pin,[I.source.pin.bytes,I.source.pin.sha256])&&target.source_git_sha1===I.source.pin.git_blob_sha1&&pin(peer.modules[0].source,I.source.pin));
 check("corrected full audit exact current pin",()=>eq(target.audit_pin,[I.audit.pin.bytes,I.audit.pin.sha256])&&target.audit_git_sha1===I.audit.pin.git_blob_sha1&&pin(peer.modules[0].current_full_audit,I.audit.pin));
 check("combined namespace peer selects current module",()=>target.source_review_blob===I.source_peer.pin.git_blob_sha1&&eq(target.source_review_selected_record,["modules",0])&&peer.modules[0].module===module);
 check("original mathematical peer retained without reexecution",()=>pin(target.retained_mathematical_source_review,I.original_source_peer.pin)&&pin(peer.modules[0].retained_mathematical_peer,I.original_source_peer.pin)&&peer.modules[0].retained_comparisons===189);
 check("namespace inverse and original full audit authority bound",()=>pin(peer.modules[0].exact_delta,I.audit_delta.pin)&&pin(peer.modules[0].prior_full_audit,I.original_audit.pin));
 for(const k of ["source","audit"]){
  const commands=txt(k).split("\n").filter(x=>x.trimStart().startsWith("#"));
  const imports=[...txt(k).matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const queries=commands.map(c=>c.startsWith("#check ")?["check",c.slice(7)]:["axioms",c.slice(14)]);
  check(k+" six exact ordered commands/queries",()=>commands.length===6&&eq(commands,target[k+"_commands"])&&eq(queries,target[k+"_queries"]));
  check(k+" exact direct imports",()=>eq(imports,target[k+"_imports"]));
 }
 check("source/full inventory 9/7/0 and three literal declarations",()=>eq(temp.current_source_authority.public_arities,[9,7,0])&&eq(temp.current_source_authority.full_literal_arities,[9,7,0])&&target.literal_declarations===3&&target.public_theorem_declarations===3&&(txt("audit").match(/^theorem\s/gm)||[]).length===3);
 const sm=j("source_publication_metadata"),sd=JSON.parse(sm.source_directory_response),pd=JSON.parse(sm.peer_directory_response);
 check("immutable source/audit/current peer directory joins",()=>sm.files.length===3&&sm.files.every(f=>{const a=[...sd,...pd].find(x=>x.path===f.path),p=I[f.kind].pin;return a&&a.sha===p.git_blob_sha1&&a.size===p.bytes&&f.git_blob_sha1===p.git_blob_sha1&&f.bytes===p.bytes&&f.commit===sm.commit;}));
 check("current exact publication and reviewer-origin pin",()=>["source_publication","source_review_publication"].every(k=>target[k]===sm.commit)&&sm.commit==="aed6e5a298130deb9dd1f046bca8e2b3a990d031"&&target.source_review_origin.blob_sha===I.source_peer.pin.git_blob_sha1);
 check("LiteralAudit exact body copies to native Audit alias",()=>target.audit_archive_path==="source/"+module+"Audit.lean.txt"&&target.audit_origin.path.endsWith(module+"LiteralAudit.lean.txt")&&inst.files.find(x=>x.kind==="audit").path.endsWith(target.audit_archive_path));
 check("ten required physical inputs include exact standard alias",()=>inst.files.length===10&&new Set(inst.files.map(x=>x.path)).size===10&&inst.files.every(f=>f.required===true&&pin(f.pin,I[f.kind].pin))&&inst.files.find(x=>x.kind==="standard").path===root+"/STANDARD_LIBRARY_PINS.json");
 check("operative root/workflow agree in controls",()=>inst.root===root&&inst.workflow_path===wf&&r.includes('PACKET = "'+root+'"')&&w.includes("P196_PACKET: "+root)&&temp.workflow_path===wf);
 check("fresh activation/owner/review/ledger remain null",()=>["preparation_commit","actual_head","owner_authorization","activation","ledger","current_review_body"].every(k=>inst[k]===null)&&["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review"].every(k=>temp[k]===null));
 check("disabled candidate cannot authorize native entry",()=>temp.enabled===false&&target.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&temp.status==="DISABLED_GENUINE_CURRENT_OWNER_CONTROL_REVIEW_REQUIRED");
 const claim="research/checkpoints/owner-native-verification/claims/"+I.source.pin.sha256+".json",act=root+"/activations/"+I.source.pin.sha256+".json";
 check("new canonical source claim and exact ACT path",()=>temp.claim_path===claim&&temp.activation_path===act&&inst.operative_permanent_claim_path===claim&&inst.operative_activation_path===act&&w.includes("      - "+act));
 check("fresh files require exact ACT/review/ledger only",()=>eq(inst.required_fresh_files.map(x=>x.path),[root+"/CURRENT_CONTROL_REVIEW.json",root+"/CURRENT_ROOT_LEDGER.json",act])&&inst.required_fresh_files.every(x=>x.pin===null));
 check("template binds current runner/workflow/manifest/identities",()=>temp.approved_runner_sha256===I.runner.pin.sha256&&temp.approved_workflow_sha256===I.workflow.pin.sha256&&eq(temp.closed_manifest_pin,[I.manifest.pin.bytes,I.manifest.pin.sha256])&&temp.physical_custody_sha256===I.identities.pin.sha256);
 check("workflow pins runner twice and exact identity tuple",()=>count(w,I.runner.pin.sha256)===2&&w.includes("len(custody)=="+I.identities.pin.bytes)&&w.includes(I.identities.pin.sha256));
 check("1471 standard files and protected PrivateName exact",()=>j("standard").files.length===1471&&pin(temp.protected_standard_import.manifest,I.standard.pin)&&eq(temp.protected_standard_import.file,j("standard").files.find(x=>x.path==="lib/lean/Lean/PrivateName.olean"))&&temp.standard_pins_sha256===I.standard.pin.sha256);
 check("three native gates and zero provider execution",()=>eq(temp.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&eq(target.required_leaf_stage_order,temp.required_leaf_actions)&&target.required_leaf_stage_count===3&&eq(temp.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:215,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 check("original limits and 750-second wrapper retained",()=>eq(temp.limits,j("old_template").limits)&&temp.limits.memory_bytes===8589934592&&temp.limits.wall_seconds===600&&temp.limits.cpu_seconds===600&&temp.runner_budget_seconds===750);

 function block(s,name,indent){const prefix=" ".repeat(indent)+"def "+name+"(";const start=s.indexOf(prefix);if(start<0)throw Error("missing function "+name);const tail=s.slice(start);const re=indent?/\n    def |\nclass |\ndef /g:/\ndef |\nclass |\nif __name__/g;const m=re.exec(tail);return m?tail.slice(0,m.index):tail;}
 for(const [name,indent] of [["execute",4],["stage",4],["download",4],["fetch_source",4],["original_gate5_archive",4],["selected_archive",4],["original_archive_object",4],["native_environment",4],["emit_leaf_failure_excerpt",0],["emit_public_admitted_evidence",0]]){
  check("inherited exact function "+name,()=>block(r,name,indent)===block(oldr,name,indent));
 }
 check("owner authority exact except fixed workflow path",()=>block(r,"validate_owner_authorization",0).replace(wf,".github/workflows/p196-owner-first-hit-head-eleven-zero-departure.yml")===block(oldr,"validate_owner_authorization",0));
 check("activation guard exact except target status/count",()=>block(r,"validate_activation",0).replace("OWNER_APPROVED_FIRST_HIT_HEAD_ELEVEN_MINIMAL_TERMINAL_THREE_GATES","OWNER_APPROVED_FIRST_HIT_HEAD_ELEVEN_ZERO_DEPARTURE_THREE_GATES").replace('"accepted_modules": 215','"accepted_modules": 214')===block(oldr,"validate_activation",0));
 check("main exact except identity filename",()=>block(r,"main",0).replace("ACCEPTED_OBJECT_IDENTITIES_232.json","ACCEPTED_OBJECT_IDENTITIES_231.json")===block(oldr,"main",0));
 check("global serialized read-only owner workflow retained",()=>w.includes("  actions: read\n  contents: read\n")&&w.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&w.includes("timeout-minutes: 14")&&w.includes("P196_AUTHORITY_TOKEN: $"+"{{ secrets.GITHUB_TOKEN }}"));
 check("authenticated bounded no-redirect authority transport retained",()=>r.includes('headers["Authorization"] = "Bearer " + token')&&r.includes("authority_deadline = time.monotonic() + 80")&&r.includes("class NoAuthorityRedirect")&&r.includes("Required authority rate-limit wait exceeds the original deadline"));
 check("same-object native replay and full audit protection retained",()=>r.includes('require(fingerprint(target) == pin, "New object changed after default replay")')&&r.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")')&&r.includes('"-DwarningAsError=true", "-DautoImplicit=false"'));
 check("unknown historical accounting and no refund retained",()=>r.includes('prior["prior_consumed_seconds"] is None')&&r.includes('prior["unknown_historical_remainder"] == "UNQUANTIFIED"')&&r.includes('claim["bootstrap_failure_refunds_attempt"] is False'));
 return {schema:"p196-audit-existing-minimal-terminal215-current-control-evidence-v1",reviewer:"/root/audit_existing",counts:{comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,runner_groups:18,workflow_groups:10,metadata_documents:5,metadata_operations:770,property_order_operations:0},comparisons:rows,scope:{old_author_suite_executed:0,old_control_suite_executed:0,source_math_suite_executed:0,native:0,provider:0,archive_or_object_payload_reads:0,refs:0},candidate_changes:0};
}
