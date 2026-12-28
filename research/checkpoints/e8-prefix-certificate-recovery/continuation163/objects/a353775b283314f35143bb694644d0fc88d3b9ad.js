function ReviewSeventhControls(I,H,G){
 const checks=[],ck=(id,ok,detail=null)=>checks.push({check:id,result:ok?"PASS":"FAIL",detail});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),rawEq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&["git_blob","sha256","bytes"].every(k=>a[k]===b[k]);
 const clone=x=>JSON.parse(JSON.stringify(x)),ser=x=>JSON.stringify(x,null,2)+"\n";
 const t=k=>I.records[k].text,j=k=>JSON.parse(t(k)),pin=k=>I.records[k].pin;
 for(const [k,v]of Object.entries(I.records))ck("complete_ordinary_body:"+k,pinEq(G.textPin(v.text),v.pin),v.pin);
 const P=j("packet"),A=j("api"),C=j("config"),O=j("outer"),B=j("baseline_outer"),F=j("plan"),target=P.target_order[0],D=j("required105"),M=j("accepted_map"),IR=j("accepted_receipt"),IP=j("accepted_plan"),SA=j("root_source_admission"),RT=j("runtime");
 ck("fixed_ROOT160",P.fixed_parent==="d527cab7d5a259d2805ed09b6b8d0aa059540ed9"&&P.fixed_parent_tree==="937f822862ab84362dec465dbe94636dc751f393"&&C.parent===P.fixed_parent&&C.parent_tree===P.fixed_parent_tree,P.fixed_parent);
 ck("actual625_single_contract",Object.keys(M).length===625&&eq(O.accepted_input,P.accepted_input.contract)&&eq(F.native_input,O.accepted_input)&&eq(C.accepted_input,O.accepted_input),O.accepted_input);
 for(const[k,digestKey]of[["accepted_map","modules_sha256"],["accepted_receipt","intake_receipt_sha256"],["accepted_plan","source_plan_sha256"]])ck("actual625_identity:"+k,pin(k).sha256===O.accepted_input[digestKey]&&pinEq(pin(k),P.accepted_input[{accepted_map:"map",accepted_receipt:"receipt",accepted_plan:"plan"}[k]]),pin(k));
 ck("actual625_root_authority",pinEq(pin("accepted_root"),P.accepted_input.root)&&pinEq(SA.accepted_input.root,pin("accepted_root")),pin("accepted_root"));
 ck("actual625_receipt",IR.status==="EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"&&IR.compilers_invoked===0&&IR.checkers_invoked===0&&IR.pairs===625&&IR.modules_sha256===pin("accepted_map").sha256&&IR.source_plan_sha256===pin("accepted_plan").sha256,{status:IR.status,pairs:IR.pairs});
 ck("source_admission_uncompiled",SA.status==="ACTUAL_SOURCE_FREEZE_ADMITTED_UNCOMPILED_READY_FOR_NATIVE_CONTROLS"&&SA.source_compiled===false&&SA.native_result===null&&SA.new_kernel_modules===0,SA.status);
 for(const [k,field]of[["source","source"],["source_api","source_api"],["source_packet","source_packet"],["source_genuine","source_genuine"],["plan","plan"],["freeze","freeze"],["staging","staging"],["changes","changes"],["commit_record","commit_record"]])ck("admitted_source_pin:"+k,pinEq(pin(k),SA.actual_source[field]),pin(k));
 ck("one_new_target_two_endpoints",P.target_count===1&&P.endpoint_count===2&&eq(Object.keys(F.modules),[target])&&eq(O.proof.target_order,[target])&&eq(F.target_order,[target])&&F.modules[target].endpoints.length===2&&eq(F.modules[target].endpoints,P.endpoints),{target,endpoints:P.endpoints});
 ck("new_target_absent_from_input",!Object.hasOwn(M,target),target);
 ck("unchanged_target_source",F.modules[target].sha256===pin("source").sha256&&F.modules[target].bytes===pin("source").bytes&&pinEq(P.source,pin("source")),pin("source"));
 ck("direct_accepted_Sixth_only",eq(F.modules[target].imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&eq(D.imports,F.modules[target].imports),F.modules[target].imports);
 ck("exact105_record_count",D.count===105&&Object.keys(D.records).length===105&&D.original_record_count===102&&D.accepted_tail_count===1&&D.accepted_carry_count===1&&D.accepted_sixth_count===1,{count:D.count});
 for(const [name,record]of Object.entries(D.records))ck("full105_record_in_actual625:"+name,eq(record,M[name]),{module:name,record_pin:G.textPin(JSON.stringify(record))});
 const old104=j("source_dependencies").complete_required104_records;
 ck("historical104_record_count",Object.keys(old104).length===104,Object.keys(old104).length);
 for(const [name,record]of Object.entries(old104))ck("historical104_record_unchanged:"+name,eq(record,D.records[name]),name);
 const needed=new Set(),visiting=new Set(),builtins=new Set();
 function visit(m){if(needed.has(m))return;if(!m.startsWith("P196.")){builtins.add(m);return;}if(visiting.has(m))throw Error("dependency cycle");ck("required_import_present:"+m,Object.hasOwn(M,m),m);if(!M[m])return;visiting.add(m);for(const n of M[m].imports)visit(n);visiting.delete(m);needed.add(m);}
 for(const m of F.modules[target].imports)visit(m);
 ck("computed_exact_transitive105",eq([...needed].sort(),Object.keys(D.records).sort()),{computed:needed.size,declared:105});
 ck("compiler_imports_separate",eq([...builtins].sort(),D.compiler_imports.slice().sort()),[...builtins].sort());
 ck("no_input_union_or_pending_provider",D.input_union===false&&D.pending_external_source_dependencies.length===0&&P.input_union===false&&P.accepted_sources_recompiled===false&&P.accepted_objects_replayed===false,null);
 const source=t("source"),SAPI=j("source_api");
 ck("complete_public_types_reused",A.complete_public_types.length===2&&SAPI.public_endpoints.length===2,null);
 for(const e of A.complete_public_types){const s=SAPI.public_endpoints.find(x=>x.name===e.name);ck("public_header_exact:"+e.name,!!s&&s.header===e.statement&&e.header===e.statement+" :="&&pinEq(G.textPin(e.header),e.pin)&&pinEq(s.header_pin,e.statement_pin),e.pin);ck("public_statement_source_slice:"+e.name,source.slice(e.start_utf16,e.type_end_utf16)===e.statement&&pinEq(G.textPin(e.statement),e.statement_pin),e.statement_pin);}
 const files=j("executable_inverse").files;
 function patches(label,old,current,groups){let value=old;
  for(let n=0;n<groups.length;n++){const g=groups[n],pos=g.offsets_utf16??g.regions?.map(x=>x.before_start_utf16),count=g.occurrences??g.count;
   ck("patch_count:"+label+":"+n,Array.isArray(pos)&&pos.length===count,{name:g.name,count});
   if(g.before)ck("patch_before_pin:"+label+":"+n,pinEq(G.textPin(value),g.before),g.before);
   for(let i=0;i<pos.length;i++)ck("patch_exact_old_region:"+label+":"+n+":"+i,value.slice(pos[i],pos[i]+g.old.length)===g.old,{offset:pos[i],name:g.name});
   for(let i=pos.length-1;i>=0;i--)value=value.slice(0,pos[i])+g.new+value.slice(pos[i]+g.old.length);
   if(g.after)ck("patch_after_pin:"+label+":"+n,pinEq(G.textPin(value),g.after),g.after);
   if(g.regions)for(const r of g.regions)ck("patch_new_region:"+label+":"+n+":"+r.after_start_utf16,value.slice(r.after_start_utf16,r.after_end_utf16)===g.new,{start:r.after_start_utf16,end:r.after_end_utf16});
  }
  ck("whole_forward_exact:"+label,value===current,{before:G.textPin(old),after:G.textPin(current)});
  value=current;for(let n=groups.length-1;n>=0;n--){const g=groups[n],pos=g.regions?g.regions.map(x=>x.after_start_utf16):g.offsets_utf16.map((x,i)=>x+i*(g.new.length-g.old.length));
   for(let i=0;i<pos.length;i++)ck("patch_exact_reverse_region:"+label+":"+n+":"+i,value.slice(pos[i],pos[i]+g.new.length)===g.new,{offset:pos[i],name:g.name});
   for(let i=pos.length-1;i>=0;i--)value=value.slice(0,pos[i])+g.old+value.slice(pos[i]+g.new.length);
  }ck("whole_reverse_exact:"+label,value===old,{groups:groups.length});
 }
 for(const [file,d]of Object.entries(files)){ck("executable_source_pins:"+file,pinEq(pin("baseline_"+file),d.before)&&pinEq(pin(file),d.after),{before:d.before,after:d.after});patches(file,t("baseline_"+file),t(file),d.groups);}
 patches("workflow",t("baseline_workflow"),t("workflow"),j("workflow_inverse").groups);
 function jsonInverse(label,beforeText,afterText,d){
  ck("json_before_after_pins:"+label,pinEq(G.textPin(beforeText),d.before)&&pinEq(G.textPin(afterText),d.after),{before:d.before,after:d.after});
  function apply(reverse){let value=JSON.parse(reverse?afterText:beforeText);
   for(const [i,g]of (reverse?d.groups.slice().reverse():d.groups).entries()){
    const from=reverse?g.after:g.before,to=reverse?g.before:g.after;
    if(g.path.length===0){ck("json_root_precondition:"+label+":"+reverse+":"+i,rawEq(value,from),g.path);value=clone(to);continue;}
    const keys=g.path.slice(),last=keys.pop();let at=value;for(const k of keys)at=at[k];
    const has=Object.hasOwn(at,last);
    ck("json_precondition:"+label+":"+reverse+":"+i,reverse?rawEq(at[last],from):has===g.before_exists&&(!g.before_exists||rawEq(at[last],from)),g.path);
    if(reverse&&!g.before_exists)delete at[last];else at[last]=clone(to);
   }return ser(value);
  }
  ck("json_whole_forward:"+label,apply(false)===afterText,{groups:d.groups.length});
  ck("json_whole_reverse:"+label,apply(true)===beforeText,{groups:d.groups.length});
 }
 jsonInverse("outer",t("baseline_outer"),t("outer"),j("outer_inverse"));
 jsonInverse("API",t("baseline_API"),t("api"),j("API_inverse"));
 jsonInverse("runtime",t("baseline_runtime"),t("runtime"),j("runtime_inverse"));
 jsonInverse("call",t("baseline_call"),t("call"),j("contract_inverses").call);
 jsonInverse("source_contract",t("baseline_source_contract"),t("source_contract"),j("contract_inverses").source);
 let definitions=0,unchanged=0;const changed=[];
 function signatureEnd(s,start){let depth=0,quote=null,escaped=false;for(let i=start;i<s.length;i++){const c=s[i];if(quote){if(escaped){escaped=false;continue;}if(c==="\\"){escaped=true;continue;}if(c===quote)quote=null;continue;}if(c==='"'||c==="'"){quote=c;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0)return i+1;}throw Error("signature end");}
 for(const group of A.function_API.groups){
  const role=group.file==="restore"?"transport":group.file,bs=t("baseline_"+role),cs=t(role);
  ck("function_source_binding:"+role,pinEq(pin("baseline_"+role),group.baseline_source)&&pinEq(pin(role),group.current_source),{role});
  const lists=[...bs.matchAll(/^def ([A-Za-z_]\w*)\s*\(/gm)].map(m=>m[1]);
  const currentLists=[...cs.matchAll(/^def ([A-Za-z_]\w*)\s*\(/gm)].map(m=>m[1]);
  ck("complete_function_inventory:"+role,eq(lists,currentLists)&&eq(lists,group.definitions.map(d=>d.name))&&lists.length===group.definition_count,{count:lists.length});
  for(const d of group.definitions){definitions++;for(const side of ["baseline","current"]){const v=d[side],s=side==="baseline"?bs:cs,key=role+"."+d.name+"."+side;
    ck("complete_function_slice:"+key,s.slice(v.start_utf16,v.end_utf16)===v.text,{start:v.start_utf16,end:v.end_utf16});
    ck("complete_function_pin:"+key,pinEq(G.textPin(v.text),v.pin),v.pin);
    const end=signatureEnd(s,v.start_utf16);
    ck("exact_signature_header:"+key,s.slice(v.start_utf16,end)===v.header&&end===v.header_end_utf16,{header:v.header,end});
   }
   const same=d.baseline.text===d.current.text;ck("body_change_flag:"+role+"."+d.name,same===d.whole_bytes_unchanged,same);
   ck("unchanged_header:"+role+"."+d.name,d.baseline.header===d.current.header&&d.header_unchanged===true,d.current.header);
   if(same)unchanged++;else changed.push(role+"."+d.name);
  }
 }
 ck("exact65_definitions60_whole",definitions===65&&unchanged===60,{definitions,unchanged});
 ck("only_five_literal_function_changes",eq(changed.sort(),["wrapper.common","wrapper.restore","wrapper.gate","wrapper.package","assembler.main"].sort()),changed);
 for(const side of ["baseline","current"]){const w=t(side==="baseline"?"baseline_workflow":"workflow"),arr=A.workflow_python_blocks[side];ck("three_complete_embedded_python_blocks:"+side,arr.length===3,arr.length);for(let i=0;i<arr.length;i++){const b=arr[i];ck("embedded_python_slice:"+side+":"+i,w.slice(b.start_utf16,b.end_utf16)===b.text,{start:b.start_utf16,end:b.end_utf16});ck("embedded_python_pin:"+side+":"+i,pinEq(G.textPin(b.text),b.pin),b.pin);}}
 const w=t("workflow"),wm=w.match(/          sparse-checkout: \|\n((?:            [^\n]+\n)+)/);ck("sparse_selector_block",!!wm,null);
 const selectors=wm?wm[1].split("\n").filter(Boolean).map(x=>x.trim().replace(/^\//,"")):[];
 ck("exact107_selectors",selectors.length===107&&new Set(selectors).size===107&&eq(selectors,RT.entries.map(x=>x.path)),{selectors:selectors.length,entries:RT.entries.length});
 ck("workflow_outer_runtime_pins",pinEq(RT.workflow,pin("workflow"))&&pinEq(RT.outer,pin("outer")),null);
 for(const e of RT.entries){ck("runtime_regular_immutable:"+e.path,e.mode==="100644"&&e.type==="blob"&&e.pin.bytes>0&&/^[0-9a-f]{40}$/.test(e.pin.git_blob),e.pin);
  const rec=Object.values(I.records).find(r=>r.pin.git_blob===e.pin.git_blob);
  if(!e.opaque)ck("runtime_ordinary_full_body:"+e.path,!!rec&&pinEq(rec.pin,e.pin),e.pin);
 }
 const parts=j("parts_manifest");ck("exact77_current_parts",parts.parts.length===77&&parts.artifact_id===18025342376&&parts.original_member_bytes===321264118&&parts.original_member_git_blob_created===false,{parts:parts.parts.length});
 for(let i=0;i<parts.parts.length;i++){const b=parts.parts[i],e=RT.entries.find(r=>r.path===b.path);ck("opaque_part_metadata_binding:"+i,!!e&&e.opaque===true&&e.pin.git_blob===b.git_blob_sha&&e.pin.sha256===b.sha256&&e.pin.bytes===b.bytes&&b.offset===i*4194304,{path:b.path,bytes:b.bytes});}
 ck("virtual_archive_not_remote",P.native_intake_whole_UNCREATED_NEVERFETCH.whole_git_object_created===false&&P.native_intake_whole_UNCREATED_NEVERFETCH.git_blob===parts.original_member_git_blob_sha&&P.native_intake_whole_UNCREATED_NEVERFETCH.sha256===parts.original_member_sha256,null);
 ck("all_original_controls_resource_limits_unchanged",eq(O.limits,B.limits)&&eq(O.runtime_artifact,B.runtime_artifact)&&eq(A.resources,O.limits),O.limits);
 for(const key of ["controller_sha256","utility_sha256","compiler_sha256","checker_sha256","checker_source_commit","base_commit"])ck("proof_gate_immutable:"+key,O.proof[key]===B.proof[key],O.proof[key]);
 ck("current279f_every_selected_binding",O.proof.intake_sha256===pin("current_validator").sha256&&F.intake_sha256===pin("current_validator").sha256&&F.required_result_intake.sha256===pin("current_validator").sha256&&IP.intake_sha256===pin("current_validator").sha256,pin("current_validator"));
 ck("exact39b5_selected_transport",pin("transport").git_blob==="39b5d8e10f8d772e7acc0b05b42ee113174d4fd7"&&O.helpers.content_transport.sha256===pin("transport").sha256&&O.helpers.content_transport.bytes===pin("transport").bytes,pin("transport"));
 const hc=j("helper_contract"),writes=j("staging").writes;
 for(const h of hc.mandatory_adjacent_providers){const matches=writes.filter(x=>x.path.endsWith("/"+h.filename));ck("adjacent_historical_provider:"+h.filename,matches.length===1&&matches[0].sha256===h.pin.sha256&&matches[0].bytes===h.pin.bytes,h.pin);}
 for(const key of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])ck("restoration_input_frozen_plan_equality:"+key,eq(F[key],IP[key]),key);
 ck("exact_input_plan_status",IP.schema==="e8-native-passed-prefix-intake-plan-v1"&&IP.status==="ORIGINAL_SIXTH03_PASSED_NATIVE_BATCH_INPUT_PLAN",IP.status);
 ck("source_local_tuple_and_bundle",O.proof.source_commit===SA.LOCAL_source_commit&&O.proof.source_tree===SA.LOCAL_source_tree&&O.proof.source_bundle.sha256===SA.opaque_bundle.sha256&&O.proof.source_bundle.bytes===SA.opaque_bundle.bytes&&SA.LOCAL_remote_GET_forbidden===true,{commit:O.proof.source_commit,tree:O.proof.source_tree});
 ck("exact374_graft_authority",Object.entries(SA.future_native.explicit_original_graft).every(([k,v])=>eq(P.original_graft[k],v))&&P.original_graft.files===374&&P.original_graft.tree==="39b53486c1dc2840971b6992c0fed0186152fa48",P.original_graft);
 ck("fresh_attempt_no_result_claim",P.actual_native_result===null&&P.source_compiled===false&&P.new_kernel_modules===0&&P.new_kernel_endpoints===0&&j("call").attempt===1,null);
 ck("no_accepted_recompile_replay",P.accepted_sources_recompiled===false&&P.accepted_objects_replayed===false&&j("call").scope.no_accepted_source_compilation&&j("call").scope.no_accepted_object_replay,null);
 return {schema:"p196.e8.seventh-native01-independent-control-checks.v1",status:checks.every(x=>x.result==="PASS")?"PASS":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>x.result!=="PASS").length,checks,scope:{source_only:true,original_requests:0,opaque_reads:0,LOCAL_GETs:0,runtime:0,compiler:0,refs:0}};
}
