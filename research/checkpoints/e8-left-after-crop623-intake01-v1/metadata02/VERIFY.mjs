// Offline immutable-text verifier. No Git/network/runtime/proof actions.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
export function verifyLeftIntake(input, pinText, hashTree) {
  const checks=[];
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
  const files=input.files, byPath=Object.fromEntries(files.map(f=>[f.path,f])), bySha=Object.fromEntries(files.map(f=>[f.pin.git_blob,f]));
  const one=role=>{const a=files.filter(f=>f.role===role);if(a.length!==1)throw Error("role cardinality "+role);return a[0];};
  const val=role=>JSON.parse(one(role).text);
  const source=pin=>{if(!bySha[pin.git_blob])throw Error("missing body "+pin.git_blob);return bySha[pin.git_blob].text;};
  const matchPin=(s,p)=>{const q=pinText(s);return q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes;};
  ck("input_manifest_unique_paths",new Set(files.map(f=>f.path)).size===files.length);
  for(const f of files)ck("complete_body:"+f.path,matchPin(f.text,f.pin),{pin:f.pin});
  const inv=val("FULL_FORWARD_REVERSE_DERIVATION").transformations;
  function positions(s,t){const a=[];let p=0;while((p=s.indexOf(t,p))>=0){a.push(p);p+=t.length;}return a;}
  for(const [name,v] of Object.entries(inv)){
    const before=source(v.baseline),after=source(v.current);
    if(v.groups){
      let cur=before;
      for(const g of v.groups){
        const pos=positions(cur,g.before);
        ck("inverse_pre:"+name+":"+g.index,matchPin(cur,g.before_pin)&&eq(pos,g.positions_before_utf16)&&pos.length===g.count,{label:g.label,count:g.count});
        cur=cur.split(g.before).join(g.after);
        ck("inverse_post:"+name+":"+g.index,matchPin(cur,g.after_pin)&&eq(g.positions_after_utf16,g.positions_before_utf16.map((p,i)=>p+i*(g.after.length-g.before.length)))&&g.positions_after_utf16.every(p=>cur.slice(p,p+g.after.length)===g.after));
      }
      ck("inverse_forward:"+name,cur===after);
      for(const g of [...v.groups].reverse()){
        ck("inverse_reverse_pre:"+name+":"+g.index,matchPin(cur,g.after_pin)&&eq(g.positions_after_utf16,g.positions_before_utf16.map((p,i)=>p+i*(g.after.length-g.before.length)))&&g.positions_after_utf16.every(p=>cur.slice(p,p+g.after.length)===g.after));
        for(const p of [...g.positions_after_utf16].reverse())cur=cur.slice(0,p)+g.before+cur.slice(p+g.after.length);
        ck("inverse_reverse_post:"+name+":"+g.index,matchPin(cur,g.before_pin));
      }
      ck("inverse_reverse:"+name,cur===before);
    }else{
      let obj=JSON.parse(before),cur=JSON.parse(after);
      ck("json_root_uniqueness:"+name,new Set(v.roots.map(r=>r.key)).size===v.roots.length);
      for(const r of v.roots){ck("json_root_before:"+name+":"+r.key,eq(obj[r.key],r.before));obj[r.key]=r.after;}
      ck("json_forward:"+name,eq(obj,cur)&&JSON.stringify(obj,null,2)+"\n"===after);
      for(const r of [...v.roots].reverse()){ck("json_root_after:"+name+":"+r.key,eq(cur[r.key],r.after));cur[r.key]=r.before;}
      ck("json_reverse:"+name,eq(cur,JSON.parse(before))&&JSON.stringify(cur,null,2)+"\n"===before);
    }
  }
  ck("exact_derivation_group_counts",inv.wrapper.groups.length===31&&inv.assembler.groups.length===17&&inv.workflow.groups.length===12&&inv.outer_plan.roots.length===11&&inv.result_plan.roots.length===2&&inv.directory.roots.length===5);
  const api=val("COMPLETE_CURRENT_CONTROL_API"), outer=val("CURRENT_OUTER_PLAN"), result=val("CURRENT_RESULT_PLAN"), directory=val("CURRENT_DIRECTORY");
  const wrapper=one("CURRENT_WRAPPER").text, workflow=one("CURRENT_WORKFLOW").text;
  function signatureEnd(src,start,end){
   let depth=0,quote=null,escape=false,comment=false;
   for(let i=start;i<end;i++){
    const c=src[i];
    if(comment){if(c==="\n")comment=false;continue;}
    if(quote){if(escape){escape=false;continue;}if(c==="\\"){escape=true;continue;}if(c===quote)quote=null;continue;}
    if(c==="'"||c==='"'){quote=c;continue;}
    if(c==="#"){comment=true;continue;}
    if("([{".includes(c)){depth++;continue;}
    if(")]}".includes(c)){depth--;if(depth<0)throw Error("negative signature depth");continue;}
    if(c===":"&&depth===0)return i+1;
   }
   throw Error("signature terminator missing");
  }
  const declMap={};
  for(const group of api.complete_declarations){
    const src=source(group.source);
    const found=[...src.matchAll(/^([ \t]*)def ([A-Za-z_]\w*)\(/gm)].map(m=>({name:m[2],indent:m[1].length}));
    ck("all_declaration_names:"+group.role,eq(found,group.declarations.map(d=>({name:d.name,indent:d.indent}))));
    for(const d of group.declarations){
      ck("declaration:"+group.role+":"+d.name+":"+d.indent,src.slice(d.start_utf16,d.end_utf16)===d.text&&src.slice(d.start_utf16,d.header_end_utf16)===d.header&&matchPin(d.text,d.pin));
      ck("declaration_header_extent:"+group.role+":"+d.name+":"+d.indent,d.start_utf16 < d.header_end_utf16 && d.header_end_utf16 <= d.end_utf16);
      ck("declaration_signature:"+group.role+":"+d.name+":"+d.indent,d.header_end_utf16 === signatureEnd(src,d.start_utf16,d.end_utf16) && d.header === src.slice(d.start_utf16,signatureEnd(src,d.start_utf16,d.end_utf16)));
      declMap[group.role+":"+d.name+":"+d.indent]=d;
    }
    if(group.entrypoint){const e=group.entrypoint;ck("entrypoint:"+group.role,src.slice(e.start_utf16,e.end_utf16)===e.text&&matchPin(e.text,e.pin));}
  }
  const baselineDecl={};
  for(const group of api.baseline_wrapper_and_assembler_declarations){
    const src=source(group.source);
    for(const d of group.declarations){
      ck("baseline_declaration:"+group.role+":"+d.name+":"+d.indent,src.slice(d.start_utf16,d.end_utf16)===d.text&&matchPin(d.text,d.pin));
      ck("baseline_header_extent:"+group.role+":"+d.name+":"+d.indent,d.start_utf16 < d.header_end_utf16 && d.header_end_utf16 <= d.end_utf16);
      ck("baseline_signature:"+group.role+":"+d.name+":"+d.indent,d.header_end_utf16 === signatureEnd(src,d.start_utf16,d.end_utf16) && d.header === src.slice(d.start_utf16,signatureEnd(src,d.start_utf16,d.end_utf16)));
      baselineDecl[group.role+":"+d.name+":"+d.indent]=d;
    }
  }
  for(const c of api.function_comparison){
    const now=declMap[c.role+":"+c.name+":"+c.indent],old=baselineDecl[c.role+":"+c.name+":"+c.indent]||now;
    ck("function_comparison:"+c.role+":"+c.name+":"+c.indent,!!now&&!!old&&eq(now.pin,c.current)&&eq(old.pin,c.baseline)&&c.header_unchanged===(now.header===old.header)&&c.complete_body_unchanged===(now.text===old.text));
  }
  ck("function_totals",api.function_comparison.length===183&&api.function_comparison.filter(c=>c.complete_body_unchanged).length===175);
  ck("changed_functions_exact",eq(api.function_comparison.filter(c=>!c.complete_body_unchanged).map(c=>c.role+":"+c.name).sort(),["wrapper:common","wrapper:result_contract","wrapper:exact_native_bundle","wrapper:intake_plan","wrapper:actual_intake","wrapper:intake","wrapper:pack","saved_original_assembler:main"].sort()));
  for(const b of api.workflow_python_blocks)ck("workflow_python:"+b.index,workflow.slice(b.start_utf16,b.end_utf16)===b.text&&matchPin(b.text,b.pin));
  ck("workflow_python_count",api.workflow_python_blocks.length===3);
  function constant(name){const m=wrapper.match(new RegExp("^"+name+" = (.+)$","m"));if(!m)throw Error("constant "+name);return JSON.parse(m[1].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));}
  for(const [n,v] of Object.entries({REPO:outer.repository,BRANCH:outer.branch,WORKFLOW:outer.workflow_path,SCHEMA:outer.schema,LIMITS:outer.limits,PARENT:outer.accepted_parent,HELPERS:outer.helpers,SOURCE_BINDING:outer.source,ORIGINAL_INTAKE:outer.original_intake,EXPECTED_RESULT:outer.expected_result,APPROVALS:outer.approvals,RESULT_ARTIFACT:outer.artifacts.original_result}))
    ck("wrapper_plan_constant:"+n,eq(constant(n),v));
  ck("base_delta_constants",eq(constant("ARTIFACTS"),{base:outer.artifacts.base,delta:outer.artifacts.delta}));
  const rcontrol=constant("RESULT_PLAN_CONTROL");
  ck("result_control_exact",eq(rcontrol,Object.fromEntries(Object.entries(result).filter(([k])=>!["status","transport_artifact"].includes(k)))));
  const root=val("EXACT_ROOT_ACCEPTANCE"), crop=val("EXACT_CROP_ADMISSION"), master=val("FAILED_MASTER_UNCHANGED"), target=val("ACCEPTED_LEFT_ONLY"), failed=val("FAILED_SEAM_EXCLUDED");
  const proof=val("EXACT_NATIVE_SOURCE_PLAN"), artifact=result.transport_artifact, expected=outer.expected_result, mod=root.module;
  ck("root_schema_status",root.schema==="p196.e8.left-native01.root-accepted-prefix-v1"&&root.status==="ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_FIVE_ENDPOINTS");
  ck("root_scope",root.accepted_module_count===1&&root.accepted_endpoint_count===5&&root.endpoints.length===5&&root.new_derived_input_map===null);
  ck("root_producer",eq(root.producer,{commit:"c3798ff60d4fefb362d00fda4e67fc531260043b",run:52183335851,job:161365721351,attempt:1,overall_master:"FAILED"}));
  ck("root_approval_pin",one("EXACT_ROOT_ACCEPTANCE").pin.sha256===outer.approvals.left.sha256&&one("EXACT_ROOT_ACCEPTANCE").pin.bytes===outer.approvals.left.bytes);
  ck("root_crop_contract",eq(root.accepted_inputs.native_input_contract,outer.accepted_parent)&&root.accepted_inputs.required_project_suppliers===100&&root.accepted_inputs.all_reused_records===623&&root.accepted_inputs.new_compilation===false&&root.accepted_inputs.new_replay===false);
  ck("crop_admission",crop.status==="ADMITTED_EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP_ONLY"&&crop.all_checks_pass===true&&eq(crop.actual_tuple,outer.accepted_parent));
  ck("root_current_same_objects",root.strict_object_and_replayed_object_identical===true&&root.source_and_object_unchanged===true&&eq(root.standard_axioms,["propext","Classical.choice","Quot.sound"]));
  ck("root_compiler_checker",root.compiler.sha256===result.runtime.compiler_sha256&&root.checker.sha256===result.runtime.checker_sha256&&root.checker.commit===result.runtime.checker_commit);
  ck("local_source_identity",root.actual_unpushed_source.commit===outer.source.commit&&root.actual_unpushed_source.tree===outer.source.tree&&root.actual_unpushed_source.storage==="LOCAL_TO_ORIGINAL_RUN_NEVER_GET");
  const left=one("ACCEPTED_SOURCE_UNCHANGED");
  ck("accepted_source_pin",eq(left.pin,root.source)&&left.pin.sha256===proof.modules[mod].sha256&&left.pin.bytes===proof.modules[mod].bytes);
  for(const t of root.exact_public_types)ck("complete_public_type:"+t.name,left.text.includes(t.type)&&matchPin(t.type,t.type_pin));
  ck("exact_endpoint_list",eq(root.endpoints,proof.modules[mod].endpoints)&&eq(root.endpoints,root.exact_public_types.map(t=>t.name)));
  ck("original_scope_unchanged",proof.target_order.length===3&&proof.target_counts.modules===3&&proof.target_counts.printed_endpoints===11&&eq(constant("TARGET_ORDER"),proof.target_order)&&eq(constant("TARGET_COUNTS"),proof.target_counts));
  ck("selected_prefix_only",eq(artifact.accepted_target_order,[mod])&&eq(constant("ACCEPTED_TARGET_ORDER"),[mod])&&eq(artifact.accepted_targets[mod],{source_sha256:root.source.sha256,object_sha256:root.object.sha256,receipt_sha256:root.target_receipt.sha256}));
  ck("original_master_failed",master.status==="failed"&&root.master.sha256===one("FAILED_MASTER_UNCHANGED").pin.sha256&&expected.execution_sha256===root.master.sha256);
  ck("original_target_passed",target.status==="passed"&&target.build.exit_code===0&&target.replay.exit_code===0&&target.endpoint_audit.exit_code===0&&target.strict_object_and_replayed_object_identical===true);
  ck("failed_and_unrun_excluded",failed.status==="failed"&&eq(expected.excluded_target_order,proof.target_order.slice(1))&&eq(root.excluded.map(x=>x.module),expected.excluded_target_order));
  ck("prefix_cardinality",expected.accepted_target_count===1&&expected.accepted_endpoint_count===5&&expected.reused_existing_pair_count===623&&expected.pairs===624&&artifact.accepted_pair_count===624);
  for(const [role,field] of [["ORIGINAL_STRICT_PASS","strict_receipt"],["ORIGINAL_SAME_OBJECT_REPLAY_PASS","replay_receipt"],["ORIGINAL_IMPORTED_AXIOM_PASS","imported_audit_receipt"]]){
    const f=one(role),v=JSON.parse(f.text);ck("passed_original_receipt:"+field,root[field].sha256===f.pin.sha256&&v.exit_code===0&&!v.wall_timeout);
  }
  const map=val("COMPLETE_623_RECORDS"), req=val("COMPLETE_REQUIRED_ORIGINAL100").records, deps=val("COMPLETE_DEPENDENCY_RECORDS").records;
  ck("full_record_counts",Object.keys(map).length===623&&Object.keys(req).length===100&&Object.keys(deps).length===100&&Object.keys(master.verified_import_bindings).length===623);
  for(const [name,record] of Object.entries(map))ck("complete_parent_record:"+name,eq(record,master.verified_import_bindings[name]));
  for(const [name,record] of Object.entries(req))ck("required_complete_record:"+name,eq(record,map[name])&&eq(record,deps[name]));
  const seen=new Set(), standard=new Set(), pending=[...proof.modules[mod].imports];
  while(pending.length){const n=pending.pop();if(!n.startsWith("P196.")){standard.add(n);continue;}if(seen.has(n))continue;seen.add(n);if(!map[n])throw Error("missing dependency "+n);pending.push(...map[n].imports);}
  ck("exact_dependency_walk",eq([...seen].sort(),Object.keys(req).sort())&&eq([...standard].sort(),["Lean.PrivateName","Std"]));
  ck("new_target_not_preaccepted",!(mod in map)&&!expected.excluded_target_order.some(n=>n in map));
  ck("parent_full_pins",one("COMPLETE_623_RECORDS").pin.sha256===outer.accepted_parent.modules_sha256&&one("ACTUAL_CROP623").pin.sha256===outer.accepted_parent.intake_receipt_sha256&&one("EXACT_CROP_PLAN").pin.sha256===outer.accepted_parent.source_plan_sha256);
  const transport=val("EXACT_SELECTED_INNER_ZIP_METADATA"), sourceManifest=val("EXACT_LOCAL_SOURCE_METADATA"), native=val("EXACT_NATIVE_CONTEXT"), gate=val("EXACT_NATIVE_GATE_MANIFEST");
  for(const k of ["bytes","sha256","execution_sha256","gate_manifest_sha256","native_context_sha256","source_commit","source_tree","source_plan_sha256","native_run_id"])ck("original_transport:"+k,eq(artifact[k],transport[k]));
  ck("original_gate_count",Object.keys(gate).length===artifact.gate_manifest_entries&&one("EXACT_NATIVE_GATE_MANIFEST").pin.sha256===artifact.gate_manifest_sha256);
  ck("native_context_pin",one("EXACT_NATIVE_CONTEXT").pin.sha256===artifact.native_context_sha256&&master.native_context_sha256===artifact.native_context_sha256);
  ck("native_source_manifest_pin",one("EXACT_LOCAL_SOURCE_METADATA").pin.sha256===artifact.native_source_packet.manifest_sha256&&one("EXACT_LOCAL_SOURCE_METADATA").pin.bytes===artifact.native_source_packet.manifest_bytes);
  ck("bundle_exact_metadata",sourceManifest.bundle.bytes===outer.source.bundle.bytes&&sourceManifest.bundle.sha256===outer.source.bundle.sha256&&eq(sourceManifest.bundle.prerequisites,[outer.source.base_commit]));
  ck("native_delta_exact_metadata",sourceManifest.delta.bytes===artifact.native_source_packet.delta_bytes&&sourceManifest.delta.sha256===artifact.native_source_packet.delta_sha256);
  const pub=val("CURRENT_PRESERVED_ORIGINAL"), custody=val("ROOT_ORIGINAL_CUSTODY"), selected=directory.selected_member, observation=directory.historical_first_collector_directory_observation;
  const pubfiles=Object.fromEntries(pub.files.map(f=>[f.path,f]));
  ck("original_publication_binding",one("CURRENT_PRESERVED_ORIGINAL").pin.git_blob===custody.publication.git_blob&&pub.output_tree==="56d36053f814fd92431a9d12bc13d485d8cd85f2"&&pub.files.length===1981&&custody.original_files===1981&&custody.whole_checks===33012);
  ck("original_producer_binding",pub.original_head===root.producer.commit&&pub.original_run===root.producer.run&&pub.original_job===root.producer.job&&pub.original_attempt===1);
  ck("original_directory_exact",eq(observation,pub.archive_directories.find(d=>d.artifact_id===18006780921)));
  ck("observed_archive_limits",observation.archive_bytes===111912803&&observation.member_count===1948&&observation.expanded_bytes===295647224&&observation.maximum_regular_member_bytes===39635184&&observation.expanded_bytes<=536870912&&observation.maximum_regular_member_bytes<=67108864&&observation.member_count<=10000);
  ck("selected_inner_metadata",selected.bytes===artifact.bytes&&selected.sha256===artifact.sha256&&selected.compressed_bytes===26571309&&selected.crc32===307504805&&selected.git_blob==="0ca582b09b02db1dce0d5df5bd5a5d2b7a41212e"&&selected.name==="result_packet/native_result.zip"&&selected.directory===false);
  const member=pubfiles[selected.published_path];
  ck("selected_inner_original_pin",!!member&&member.git_blob_sha===selected.git_blob&&member.sha256===selected.sha256&&member.bytes===selected.bytes);
  const outerParts=JSON.parse(files.find(f=>f.path.endsWith("/suppliers/ORIGINAL_DATA_PARTS.json")).text);
  ck("saved_outer_parts_count",outerParts.parts.length===27&&outerParts.archive_bytes===observation.archive_bytes&&outerParts.archive_sha256===observation.archive_sha256&&outerParts.parts.reduce((s,p)=>s+p.bytes,0)===outerParts.archive_bytes);
  let offset=0;
  for(const p of outerParts.parts){const f=pubfiles[p.path];ck("saved_outer_part:"+p.path,p.offset===offset&&!!f&&f.git_blob_sha===p.git_blob_sha&&f.bytes===p.bytes&&f.sha256===p.sha256);offset+=p.bytes;}
  const checkout=val("ALL_EXACT_RUNTIME_CONSUMERS"), treeDoc=val("COMPLETE_CANONICAL_INPUT_TREE_METADATA"), trees=Object.fromEntries(treeDoc.trees.map(t=>[t.sha,t]));
  for(const t of treeDoc.trees)ck("canonical_input_tree:"+t.sha,t.truncated===false&&hashTree(t.tree)===t.sha);
  const sparse=workflow.match(/sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/);
  const paths=sparse?sparse[1].split("\n").map(l=>l.trim()).filter(Boolean).map(l=>l.replace(/^\//,"")):[];
  ck("full_runtime_sparse_list",paths.length===119&&new Set(paths).size===119&&eq([...paths].sort(),[...checkout.paths].sort()));
  for(const p of checkout.paths){
    const b=checkout.bindings[p];if(!b)throw Error("missing checkout "+p);
    if(b.kind==="NEW_DIRECT_TEXT_ALIAS"){ck("checkout_new:"+p,!!byPath[p]&&eq(byPath[p].pin,b.pin));continue;}
    const chain=b.tree_chain;let ok=chain.length>0;
    for(let i=0;i<chain.length;i++){
      const t=trees[chain[i].tree];ok=ok&&!!t;
      if(i+1<chain.length){const child=chain[i+1].path.split("/").pop(),e=t?.tree.find(x=>x.path===child);ok=ok&&e?.type==="tree"&&e.sha===chain[i+1].tree;}
    }
    const leaf=trees[chain.at(-1).tree]?.tree.find(e=>e.path===p.split("/").pop()),pin=b.pin||{git_blob:b.git_blob,bytes:b.bytes};
    ok=ok&&leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes;
    ck("checkout_existing:"+p,ok,{kind:b.kind,git_blob:pin.git_blob,bytes:pin.bytes});
    if(b.kind==="EXACT_PRESERVED_ORIGINAL_SUBTREE"){const f=pubfiles[p];ck("checkout_original_custody:"+p,!!f&&f.git_blob_sha===pin.git_blob&&f.bytes===pin.bytes&&f.sha256===pin.sha256&&chain[0].tree===custody.original_subtree);}
  }
  ck("checkout_kind_counts",Object.values(checkout.bindings).filter(b=>b.kind==="NEW_DIRECT_TEXT_ALIAS").length===14&&Object.values(checkout.bindings).filter(b=>b.kind==="EXACT_PRESERVED_ORIGINAL_SUBTREE").length===30&&Object.values(checkout.bindings).filter(b=>b.kind==="INHERITED_FIXED_PARENT_LEAF").length===75);
  ck("generated_inner_not_sparse",!checkout.paths.includes(selected.published_path)&&workflow.includes('--output "$GITHUB_WORKSPACE/'+selected.published_path+'"'));
  for(const d of checkout.runtime_descriptors){
    const f=byPath[d.path];const original=pubfiles[d.path];
    ck("runtime_descriptor:"+d.pointer,f?f.pin.sha256===d.sha256&&f.pin.bytes===d.bytes:!!original?original.sha256===d.sha256&&original.bytes===d.bytes:!!checkout.bindings[d.path]);
  }
  const scope=val("FULL_SELECTED_SOURCE_TYPE_AND_DEPENDENCY_SCOPE"), contract=val("EXPLICIT_NO_PROOF_REPETITION_CONTRACT"), resources=val("UNCHANGED_LIMITS");
  ck("scope_no_actual_successor",scope.actual_successor_map===null&&scope.actual_successor_receipt===null&&eq(scope.expected_result,expected));
  ck("copy_only_contract",Object.values(contract.actions).every(v=>v===0)&&Object.values(contract.future).every(v=>v===null));
  ck("unchanged_resources",eq(resources.wrapper,outer.limits)&&eq(resources.result_plan,result.limits)&&eq(resources.storage,result.storage)&&resources.limits_relaxed===false);
  ck("unchanged_proof_runtime",eq(result.runtime,JSON.parse(source(inv.result_plan.baseline)).runtime)&&eq(result.limits,JSON.parse(source(inv.result_plan.baseline)).limits)&&eq(result.storage,JSON.parse(source(inv.result_plan.baseline)).storage));
  ck("workflow_first_attempt",workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&wrapper.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
  ck("workflow_zero_proof_assertions",workflow.includes("proof_actions=0,runtime_downloads=0")&&wrapper.includes('rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0'));
  ck("no_imported_full_type_claim",api.precise_delta.imported_audit.includes("axioms only")&&api.precise_delta.imported_audit.includes("No imported full-type-print claim"));
  ck("fixed_source_policy",checkout.opaque_body_reads===0&&checkout.local_commit_remote_reads===0);
  return {schema:"e8-left-intake-author-static-checks-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_AND_METADATA_ONLY":"FAIL",checks,check_count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,compiler_or_runtime_invocations:0,opaque_body_reads:0,original_requests:0,ref_mutations:0,verification_scope:"Complete immutable ordinary text, exact control inverses, source/type/dependency scope, original result identities and canonical existing checkout metadata. No execution of intake or proof tools; candidate overlay verified separately."};
}
function hash(type,bytes){return createHash("sha1").update(Buffer.from(type+" "+bytes.length+"\0")).update(bytes).digest("hex");}
function pinText(s){const b=Buffer.from(s,"utf8");return {git_blob:hash("blob",b),sha256:createHash("sha256").update(b).digest("hex"),bytes:b.length};}
function treeHash(entries){const chunks=[];for(const e of [...entries].sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;})){chunks.push(Buffer.from((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),Buffer.from(e.sha,"hex"));}return hash("tree",Buffer.concat(chunks));}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
  const root=path.resolve(process.argv[2]||".");
  const manifest=JSON.parse(readFileSync(new URL("./VERIFY_INPUTS.json",import.meta.url),"utf8"));
  const files=manifest.files.map(f=>({...f,text:readFileSync(path.join(root,f.path),"utf8")}));
  const result=verifyLeftIntake({files},pinText,treeHash);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
  if(result.failed)process.exitCode=1;
}
