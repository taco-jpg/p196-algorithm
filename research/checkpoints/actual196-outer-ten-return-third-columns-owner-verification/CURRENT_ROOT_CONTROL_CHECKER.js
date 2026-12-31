function reviewTenThirdControls(x,H) {
 const checks=[],C=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);},eq=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,J=v=>JSON.stringify(v,null,2)+"\n",clone=v=>JSON.parse(JSON.stringify(v));
 const d=JSON.parse(x.delta),old=JSON.parse(x.previous_peer),t=JSON.parse(x.template),bt=JSON.parse(x.base_template),m=JSON.parse(x.manifest),bm=JSON.parse(x.base_manifest),ids=JSON.parse(x.identities),bids=JSON.parse(x.base_identities),cl=JSON.parse(x.closure),ins=JSON.parse(x.installation),sp=JSON.parse(x.source_peer),ad=JSON.parse(x.second_admission),addon=JSON.parse(x.second_addon);
 C("exact retained Root67/10 actual second controller",fp(x.previous_peer).git_blob_sha1==="6dbe9b70be22b09a093ba01456a7412717d74032"&&old.current_comparisons===67&&old.current_assessments===10&&eq(fp(x.previous_peer),d.baseline.genuine_control_peer));
 for(const k of ["runner","workflow","template","manifest","identities","closure","installation"])C("whole admitted baseline "+k,eq(fp(x["base_"+k]),old[k])&&eq(fp(x["base_"+k]),d.baseline[k]));
 C("exact admitted second authority",fp(x.second_admission).git_blob_sha1==="799407553cfdd1537794c95e9f08d61874b2dc49"&&ad.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&ad.actual.run_id===52897906083&&ad.actual.run_attempt===1&&ad.actual.conclusion==="success"&&eq(ad.actual,d.baseline.actual));
 C("baseline admission pin and original once-only accounting",["bytes","sha256","git_blob_sha1"].every(k=>d.baseline.admission[k]===fp(x.second_admission)[k])&&d.baseline.whole_seconds_already_counted_once==="26.684507070"&&d.baseline.provider_rebuild===false&&d.baseline.provider_replay===false);
 for(const role of ["runner","workflow"]) {
  const z=d.line_deltas[role],a=x["base_"+role].split("\n"),b=x[role].split("\n");
  C(role+" exact whole pins",eq(fp(x["base_"+role]),z.baseline)&&eq(fp(x[role]),z.current));
  C(role+" complete unique contextual rows",z.groups.length===(role==="runner"?20:14)&&new Set(z.groups.map(v=>v.line)).size===z.groups.length&&a.length===b.length);
  for(const v of z.groups){if(a[v.line-1]!==v.before||b[v.line-1]!==v.after)throw Error(role+" preimage "+v.line);a[v.line-1]=v.after;b[v.line-1]=v.before;}
  C(role+" whole forward reconstruction",a.join("\n")===x[role]);C(role+" whole inverse reconstruction",b.join("\n")===x["base_"+role]);
 }
 function applyMeta(input,delta,inverse) {
  let value=clone(input);const get=p=>p.reduce((a,k)=>a[k],value),ops=inverse?[...delta.operations].reverse():delta.operations;
  for(const v of ops) {
   if(v.path.length===0)throw Error("root value replacement");
   const p=get(v.path.slice(0,-1)),k=v.path.at(-1),op=inverse?({add:"remove",remove:"add",replace:"replace"})[v.op]:v.op,before=inverse?v.after:v.before,after=inverse?v.before:v.after;
   if((op==="remove"||op==="replace")&&!eq(p[k],before))throw Error("metadata preimage "+JSON.stringify(v.path));
   if(op==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
   else if(op==="add"){if(Array.isArray(p))p.splice(k,0,clone(after));else{if(Object.hasOwn(p,k))throw Error("existing metadata addition");p[k]=clone(after);}}
   else if(op==="replace")p[k]=clone(after);else throw Error("unexpected metadata operation");
  }
  for(const o of [...delta.orders].sort((a,b)=>b.path.length-a.path.length)){
   const a=get(o.path),keys=inverse?o.before:o.after;
   if(Array.isArray(a)||Object.keys(a).length!==keys.length||new Set(keys).size!==keys.length||keys.some(k=>!Object.hasOwn(a,k)))throw Error("metadata key order");
   const ordered=Object.fromEntries(keys.map(k=>[k,a[k]]));
   if(o.path.length===0)value=ordered;else get(o.path.slice(0,-1))[o.path.at(-1)]=ordered;
  }return value;
 }
 C("exact five metadata documents",eq(Object.keys(d.metadata_deltas),["identities","manifest","closure","template","installation"]));
 for(const [k,z]of Object.entries(d.metadata_deltas)){
  C(k+" exact whole metadata pins",eq(fp(x["base_"+k]),z.baseline)&&eq(fp(x[k]),z.current));
  C(k+" complete metadata forward",J(applyMeta(JSON.parse(x["base_"+k]),z,false))===x[k]);
  C(k+" complete metadata inverse",J(applyMeta(JSON.parse(x[k]),z,true))===x["base_"+k]);
 }
 C("596 nonroot operations and24 exact key order records",Object.values(d.metadata_deltas).reduce((n,z)=>n+z.operations.length,0)===596&&Object.values(d.metadata_deltas).reduce((n,z)=>n+z.orders.length,0)===24&&Object.values(d.metadata_deltas).every(z=>z.operations.every(o=>o.path.length>0)));
 const parse=s=>JSON.parse(JSON.parse(s.match(/^TARGETS = json.loads\((.+)\)$/m)[1])),targets=parse(x.runner),q=targets[0],bq=parse(x.base_runner)[0],module="Actual196OuterTenReturnThirdColumnsCore",providers=["P196.Foundations.LychrelDigitSums","Actual196OuterTenTemporalEntryCore","Actual196OuterTenReturnSecondColumnsCore"];
 C("sole new third target",targets.length===1&&q.module===module&&eq(t.target_order,[module])&&eq(m.target_order,[module])&&!providers.includes(module));
 C("retained genuine133/19 source review",fp(x.source_peer).git_blob_sha1==="16a6e6689085870d69b983cd3b2bf77b9e490305"&&sp.reviewer==="/root"&&sp.author==="/root/cap_continuation"&&sp.current_comparisons===133&&sp.mathematical_assessments===19&&eq(sp.source,fp(x.source))&&eq(sp.full_literal_audit,fp(x.audit)));
 C("exact current source/full hashes",fp(x.source).git_blob_sha1==="00dc6bf3ee9813d8c7aed98b93cd0b4c77024c13"&&fp(x.audit).git_blob_sha1==="3f77db70b96ca3754c7a1424587b13fbb8f53765");
 C("target source and full pins",q.source_git_sha1===fp(x.source).git_blob_sha1&&q.audit_git_sha1===fp(x.audit).git_blob_sha1&&eq(q.source_pin,[fp(x.source).bytes,fp(x.source).sha256])&&eq(q.audit_pin,[fp(x.audit).bytes,fp(x.audit).sha256])&&q.source_review_blob===fp(x.source_peer).git_blob_sha1);
 C("complete4/5/5 interfaces and six query outputs",eq(t.current_source_authority.public_arities,[4,5,5])&&eq(t.current_source_authority.full_literal_arities,[4,5,5])&&q.public_theorem_declarations===3&&q.literal_declarations===3&&q.definition_declarations===6&&q.predicate_declarations===5);
 for(const role of ["source","audit"]) {
  const commands=x[role].split("\n").filter(l=>/^#/.test(l)),queries=commands.map(l=>l.startsWith("#check ")?["check",l.slice(7)]:l.startsWith("#print axioms ")?["axioms",l.slice(14)]:["invalid",l]);
  C(role+" exact complete six ordered commands",commands.length===6&&eq(commands,q[role+"_commands"])&&eq(queries,q[role+"_queries"]));
  C(role+" exact original imports",eq([...x[role].matchAll(/^import (.+)$/gm)].map(v=>v[1]),q[role+"_imports"]));
 }
 C("same three gates and no enabled source authority",eq(q.required_leaf_stage_order,bq.required_leaf_stage_order)&&eq(q.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&q.required_leaf_stage_count===3&&q.enabled===false&&q.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY");
 const root="research/checkpoints/actual196-outer-ten-return-third-columns-owner-verification",wf=".github/workflows/p196-owner-actual196-outer-ten-return-third-columns.yml";
 const rg=d.line_deltas.runner.groups,lookup=Object.fromEntries(rg.map(v=>[v.line,v]));
 const expected={
  2:'"""Disabled actual196 outer-ten third-column return: one new source with3 exact accepted providers. Native authority remains unset."""',
  29:'PACKET = "'+root+'"',30:'PHYSICAL_CUSTODY = ('+fp(x.identities).bytes+', "'+fp(x.identities).sha256+'")',31:'PHYSICAL_CUSTODY_GIT = "'+fp(x.identities).git_blob_sha1+'"',
  32:"SELECTED_PROVIDERS = "+JSON.stringify(providers),
  134:lookup[134].before.replaceAll("202","203"),137:lookup[137].before.replaceAll("== 2","== 3"),142:lookup[142].before.replaceAll("== 2","== 3"),
  189:lookup[189].before.replace("== 3","== 6"),190:lookup[190].before.replace("14493312","15065944"),
  280:lookup[280].before.replace("second-columns","third-columns"),
  765:lookup[765].before.replace("== 2","== 3"),952:lookup[952].before.replace("== 2","== 3"),
  963:lookup[963].before.replace("SECOND_COLUMNS","THIRD_COLUMNS"),979:lookup[979].before.replace("second-columns","third-columns"),
  1175:lookup[1175].before.replace("SECOND_COLUMNS","THIRD_COLUMNS"),1196:lookup[1196].before.replace('"accepted_modules": 2','"accepted_modules": 3'),
  1646:lookup[1646].before.replace("_202.json","_203.json"),
  1649:'        bind_raw(custody_raw, PHYSICAL_CUSTODY, "Pinned complete203 historical identities with the selected three-provider closure")'
 };
 C("only twenty specified runner line locations",eq(rg.map(v=>v.line),[2,29,30,31,32,34,134,137,142,189,190,280,765,952,963,979,1175,1196,1646,1649]));
 for(const [n,after]of Object.entries(expected))C("runner semantic change line"+n,lookup[n].after===after);
 C("target line is only full target metadata",lookup[34].after===x.runner.split("\n")[33]&&lookup[34].after.startsWith("TARGETS = json.loads("));
 const wfReplace=s=>s.replaceAll("second-column","third-column").replaceAll("SecondColumn","ThirdColumn").replaceAll(bq.source_pin[1],fp(x.source).sha256).replaceAll(old.runner.sha256,fp(x.runner).sha256).replaceAll("_202.json","_203.json").replaceAll("==336406","==340828").replaceAll(old.identities.sha256,fp(x.identities).sha256);
 C("only fourteen specified workflow locations",eq(d.line_deltas.workflow.groups.map(v=>v.line),[1,7,20,22,32,91,93,96,97,100,101,102,128,129]));
 C("workflow changes only current names paths and exact byte pins",d.line_deltas.workflow.groups.every(v=>v.after===wfReplace(v.before)));
 C("all original202 identity records exact",ids.objects.length===203&&bids.objects.length===202&&eq(ids.objects.slice(0,202),bids.objects));
 C("original two provider carrier rows and archive literal",m.objects.length===3&&eq(m.objects.slice(0,2),bm.objects)&&eq(m.archives,bm.archives)&&Object.keys(m.archives).length===1);
 const arow=m.objects[2],irow=ids.objects[202],parts=addon.parts.map(v=>({...v,commit:addon.admission.commit}));
 C("exact admitted second addon",fp(x.second_addon).git_blob_sha1==="8d68f7e1f47662f175a9ecf7b63314c132dfaf79"&&addon.complete===true&&addon.provider_execution_permitted===false&&addon.module===providers[2]);
 C("new provider original object joins admission identity carrier",["bytes","sha256","git_blob_sha1"].every(k=>ad.object[k]===addon.expected_object[k]&&ad.object[k]===arow.expected_object[k]&&ad.object[k]===irow[k])&&irow.module===providers[2]&&arow.module===providers[2]&&irow.permissions===420&&irow.binding_match===true&&irow.symlink===false);
 C("new provider exact original three parts",parts.length===3&&eq(arow.parts,parts)&&eq(cl.second_columns_parts,parts)&&arow.encoding==="base64");
 C("new provider original admission and receipt joins",eq(arow.admission,addon.admission)&&eq(irow.root_admission,addon.admission)&&eq(arow.provenance.native_receipt,addon.native_receipt)&&arow.provenance.run_id===52897906083&&arow.provenance.job_id===163765399770&&eq(arow.provenance.provider_addon,fp(x.second_addon)));
 C("exact provider graph and source edge",eq(m.accepted_imports,{[providers[0]]:["Std"],[providers[1]]:[providers[0]],[providers[2]]:[providers[1]]})&&eq(cl.graph,{...m.accepted_imports,[module]:[providers[2]]})&&eq(cl.topological_order,providers)&&eq(cl.direct_imports,[providers[2]])&&eq(q.source_imports,[providers[2]])&&eq(cl.external,["Std"]));
 C("exact source parent imports match accepted addon",eq([...x.second_source.matchAll(/^import (.+)$/gm)].map(v=>v[1]),addon.imports)&&fp(x.second_source).git_blob_sha1===addon.source.git_blob_sha1&&eq(arow.provenance.source_imports,addon.imports));
 const counts={providers:3,historical_identities:203,git_carrier_parts:6,archive_object_members:1,archives:1,archive_download_bytes:24217736,decoded_object_bytes:15065944};
 C("counts independently total carrier objects and parts",m.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===counts.decoded_object_bytes&&m.objects.reduce((n,o)=>n+o.parts.length,0)===6&&m.objects.filter(o=>o.encoding==="archive-member").length===1);
 C("all operative count maps exact",eq(m.selected_provider_counts,counts)&&eq(t.expected_provider_counts,counts)&&eq(ins.expected_provider_counts,counts));
 C("unchanged strict resource limits",eq(t.limits,bt.limits)&&t.limits.cpu_seconds===600&&t.limits.wall_seconds===600&&t.limits.memory_bytes===8589934592&&t.runner_budget_seconds===750&&t.maximum_new_targets===1);
 C("restored providers never execute",eq(t.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:3,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0})&&cl.provider_compile===0&&cl.provider_replay===0&&eq(t.required_leaf_actions,bt.required_leaf_actions));
 C("all fresh authority unset",t.enabled===false&&t.approved_preparation_commit===null&&t.current_control_review_pin===null&&t.owner_authorization===null&&t.prior_accounting===null&&ins.owner_authorization===null&&ins.activation===null&&cl.current_authority===null);
 C("separate current source-bound activation and permanent claim",ins.root===root&&ins.workflow_path===wf&&t.workflow_path===wf&&t.activation_path===root+"/activations/"+fp(x.source).sha256+".json"&&t.claim_path==="research/checkpoints/owner-native-verification/claims/"+fp(x.source).sha256+".json"&&t.required_activation_status==="OWNER_APPROVED_ACTUAL196_OUTER_TEN_THIRD_COLUMNS_THREE_GATES");
 C("operative exact control pins",t.approved_runner_sha256===fp(x.runner).sha256&&t.approved_workflow_sha256===fp(x.workflow).sha256&&eq(t.closed_manifest_pin,[fp(x.manifest).bytes,fp(x.manifest).sha256])&&t.physical_custody_sha256===fp(x.identities).sha256&&t.standard_pins_sha256===fp(x.standard).sha256);
 C("operative source audit and peer pins",eq(t.current_source_authority.source,fp(x.source))&&eq(t.current_source_authority.audit,fp(x.audit))&&eq(t.current_source_authority.source_peer,fp(x.source_peer)));
 for(const [role,o]of [["source",q.source_origin],["audit",q.audit_origin],["source_peer",q.source_review_origin]])C("immutable source origin "+role,o.commit==="6f593076613edddef1738441155db82be8930b4d"&&o.blob_sha===fp(x[role]).git_blob_sha1&&o.whole_read===true);
 C("ten exact required physical files",ins.files.length===10&&new Set(ins.files.map(f=>f.path)).size===10&&ins.files.every(f=>f.required===true&&eq(f.pin,fp(x[f.kind]))));
 C("standard metadata retained under exact complete Root read",fp(x.standard).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&ins.files.every(f=>f.kind==="standard"?(f.whole_read===false&&typeof f.custody_qualification==="string"):f.whole_read===true));
 C("no native activation or provider acquisition claimed",ins.native_calls===0&&ins.provider_calls===0&&ins.ref_mutations===0&&cl.native===0&&cl.object_payload_reads===0);
 return {schema:"p196-root-third-column-exact-control-review-v1",status:"PASS_CURRENT_EXACT_TEN_THIRD_CONTROL_REVIEW_NATIVE_PENDING",control_author:"/root/cap_continuation",checks,current_comparisons:checks.length,targets,metadata_operations:596,metadata_orders:24,old_suites_repeated:false,native_execution:0,provider_execution:0};
}