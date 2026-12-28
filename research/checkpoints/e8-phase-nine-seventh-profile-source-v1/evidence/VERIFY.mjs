// Static source/API/dependency verifier. No network, Lean, runtime or original acquisition.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
function leanSpans(text){
 const out=text.split("");let depth=0,line=false,str=false,esc=false;
 for(let i=0;i<text.length;i++){
  const c=text[i],n=text[i+1];
  if(line){if(c==="\n")line=false;else out[i]=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){out[i]=out[i+1]=" ";depth++;i++;continue;}if(c==="-"&&n==="/"){out[i]=out[i+1]=" ";depth--;i++;continue;}if(c!=="\n")out[i]=" ";continue;}
  if(str){if(esc){esc=false;continue;}if(c==="\\"){esc=true;continue;}if(c==='"')str=false;continue;}
  if(c==='"'){str=true;continue;}
  if(c==="-"&&n==="-"){out[i]=out[i+1]=" ";line=true;i++;continue;}
  if(c==="/"&&n==="-"){out[i]=out[i+1]=" ";depth=1;i++;continue;}
 }
 if(depth||str)throw Error("unclosed comment/string");
 const clean=out.join("");
 const commands=[...clean.matchAll(/^(?:(?:private|protected|noncomputable) )*(?:def|theorem|abbrev|structure|inductive|macro|namespace|end|open|set_option|#print|import)\b/gm)].map(m=>m.index);
 const result=[];
 for(let k=0;k<commands.length;k++){
  const start=commands[k],boundary=commands[k+1]??text.length;
  const head=/^(?:(?:private|protected|noncomputable) )*(def|theorem|abbrev|structure|inductive|macro)\b/.exec(clean.slice(start));if(!head)continue;
  const kind=head[1],end=start+clean.slice(start,boundary).trimEnd().length;
  let balance=0,quoted=false,escaped=false,split=-1,sep="";
  for(let i=start+head[0].length;i<end;i++){
   const c=clean[i];
   if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}
   if(c==='"'){quoted=true;continue;}
   if("([{".includes(c)){balance++;continue;}
   if(")]}".includes(c)){balance--;continue;}
   if(balance===0){
    if(kind==="macro"&&clean.slice(i,i+2)==="=>"){split=i;sep="=>";break;}
    if((kind==="structure"||kind==="inductive")&&/^where\b/.test(clean.slice(i))){split=i;sep="where";break;}
    if(!["macro","structure","inductive"].includes(kind)&&clean.slice(i,i+2)===":="){split=i;sep=":=";break;}
   }
  }
  if(split<0)throw Error("no declaration boundary at "+start+" "+kind);
  const headerEnd=start+clean.slice(start,split).trimEnd().length;
  const raw=text.slice(start,end),header=text.slice(start,headerEnd);
  const name=kind==="macro"?/^macro "([^"]+)"/.exec(header)?.[1]:/^(?:(?:private|protected|noncomputable) )*\w+\s+([A-Za-z_][A-Za-z_0-9'.]*)/.exec(header)?.[1];
  if(!name)throw Error("missing declaration name "+header);
  result.push({name,kind,private:header.startsWith("private "),start_utf16:start,type_end_utf16:headerEnd,body_start_utf16:split+sep.length,end_utf16:end,header,text:raw});
 }
 return result;
}
export function verifySeventh(input,pinText,extract){
 const checks=[],ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const files=input.files,bySha=Object.fromEntries(files.map(f=>[f.pin.git_blob,f]));
 const one=role=>{const xs=files.filter(f=>f.role===role);if(xs.length!==1)throw Error("role count "+role);return xs[0];};
 const value=role=>JSON.parse(one(role).text);
 const samePin=(text,p)=>{const q=pinText(text);return q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes;};
 const body=p=>{const f=bySha[p.git_blob];if(!f)throw Error("missing body "+p.git_blob);return f.text;};
 ck("unique_input_paths",new Set(files.map(f=>f.path)).size===files.length);
 for(const f of files)ck("full_body:"+f.path,samePin(f.text,f.pin),{pin:f.pin});
 const src=one("NEW_SOURCE").text,api=value("COMPLETE_SOURCE_API"),dep=value("COMPLETE_LOGICAL_DEPENDENCIES");
 ck("source_pin",samePin(src,api.source));
 ck("one_direct_accepted_import",eq(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"])&&eq(api.imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]));
 ck("exact_options",eq(src.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 ck("single_namespace",eq(src.split("\n").filter(l=>l.startsWith("namespace ")),["namespace "+api.namespace])&&eq(src.split("\n").filter(l=>l.startsWith("end ")),["end "+api.namespace]));
 ck("no_proof_holes_or_alternate_evaluator",!(/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b|ofReduceBool/.test(src)));
 const own=extract(src);ck("complete_own_names",eq(own.map(d=>[d.kind,d.name,d.private]),api.own_declarations.map(d=>[d.kind,d.name,d.private]))&&own.length===17);
 function checkSpan(label,s,d){
  ck("span_extent:"+label,0<=d.start_utf16&&d.start_utf16<d.type_end_utf16&&d.type_end_utf16<=d.body_start_utf16&&d.body_start_utf16<=d.end_utf16&&d.end_utf16<=s.length);
  ck("span_header:"+label,s.slice(d.start_utf16,d.type_end_utf16)===d.header&&samePin(d.header,d.header_pin));
  ck("span_body:"+label,s.slice(d.start_utf16,d.end_utf16)===d.text&&samePin(d.text,d.pin));
  const actual=extract(s).find(x=>x.name===d.name&&x.kind===d.kind);ck("span_exact_command:"+label,!!actual&&["start_utf16","type_end_utf16","body_start_utf16","end_utf16","header","text"].every(k=>actual[k]===d[k]));
 }
 for(const d of api.own_declarations)checkSpan("own:"+d.name,src,d);
 ck("two_public_endpoints",api.public_endpoints.length===2&&eq(api.public_endpoints.map(e=>e.name),["NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_selected_seventh_profile","NeutralNineCap.EightBulkPhaseNineSeventhProfile.returning_phase_nine_ten_thirteen_seventh_ge_ten"]));
 for(const e of api.public_endpoints){const d=own.find(d=>api.namespace+"."+d.name===e.name);ck("public_type:"+e.name,!!d&&!d.private&&d.kind==="theorem"&&d.header===e.header&&samePin(e.header,e.header_pin));}
 ck("exact_axiom_selectors",eq(src.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>api.namespace+"."+l.slice(14)),api.public_endpoints.map(e=>e.name)));
 ck("supplier_count",api.supplier_spans.length===55&&api.complete_provider_sources.length===9);
 for(const d of api.supplier_spans)checkSpan("supplier:"+d.provider_key+":"+d.name,body(d.source),d);
 for(const b of api.complete_private_macro_bindings){
  const ms=body(b.macro_source);const md=extract(ms).find(x=>x.kind==="macro"&&x.name===b.macro);
  ck("macro_complete:"+b.macro,!!md&&samePin(md.text,b.macro_declaration_pin));
  ck("macro_exact_target:"+b.macro,!!md&&md.text.includes("\x60"+b.module)&&md.text.includes("\x60"+b.qualified_declaration));
  checkSpan("macro_target:"+b.macro,body(b.source),b.declaration);
  ck("private_target:"+b.macro,b.declaration.private===true&&b.qualified_declaration.endsWith("."+b.declaration.name));
 }
 ck("macro_binding_count",api.complete_private_macro_bindings.length===15);
 const base=value("ONE_ADMITTED_BASE_MAP"),required=value("ORIGINAL_REQUIRED104");
 ck("one_admitted_input_map",Object.keys(base).length===624&&dep.accepted_input.map.git_blob===one("ONE_ADMITTED_BASE_MAP").pin.git_blob&&dep.accepted_input.admission.git_blob===one("ONE_ADMITTED_BASE_ROOT").pin.git_blob);
 ck("all_required_records_retained",required.count===104&&Object.keys(required.records).length===104&&eq(required.records,dep.complete_required104_records));
 for(const [name,r] of Object.entries(dep.complete_required104_records)){
  ck("full_accepted_record:"+name,eq(r,base[name]));
  ck("complete_record_shape:"+name,typeof r.source==="string"&&typeof r.object==="string"&&/^[a-f0-9]{64}$/.test(r.source_sha256)&&/^[a-f0-9]{64}$/.test(r.object_sha256)&&Array.isArray(r.imports)&&typeof r.provenance==="object"&&eq(Object.keys(r).sort(),(Object.prototype.hasOwnProperty.call(r,"endpoints")?["endpoints","imports","object","object_sha256","provenance","source","source_sha256"]:["imports","object","object_sha256","provenance","source","source_sha256"]))&&(!Object.prototype.hasOwnProperty.call(r,"endpoints")||Array.isArray(r.endpoints)));
 }
 ck("exact_historical_record_families",Object.values(dep.complete_required104_records).filter(r=>Object.prototype.hasOwnProperty.call(r,"endpoints")).length===15&&Object.values(dep.complete_required104_records).filter(r=>!Object.prototype.hasOwnProperty.call(r,"endpoints")).length===89);
 const seen=new Set(),active=new Set(),external=new Set();
 function walk(name){if(seen.has(name))return;if(!name.startsWith("P196.")){external.add(name);return;}if(active.has(name))throw Error("cycle "+name);const r=dep.complete_required104_records[name];if(!r)throw Error("missing "+name);active.add(name);for(const x of r.imports)walk(x);active.delete(name);seen.add(name);}
 walk("P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement");
 ck("complete_dependency_walk",seen.size===104&&eq([...seen],dep.ordered_required_modules)&&eq([...external].sort(),["Lean.PrivateName","Std"]));
 const root=value("ACCEPTED_SIXTH_ROOT"),target=value("ACCEPTED_SIXTH_TARGET"),iface=value("ACCEPTED_SIXTH_INTERFACE");
 ck("exact_accepted_sixth_root",root.status==="ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT"&&root.source.git_blob===api.accepted_direct_provider.source.git_blob);
 ck("exact_accepted_sixth_source",samePin(body(root.source),root.source)&&target.source_sha256===root.source.sha256&&iface.source.git_blob===root.source.git_blob);
 ck("exact_accepted_sixth_object_metadata",root.object.sha256===target.object_sha256&&target.object_unchanged&&target.strict_object_and_replayed_object_identical);
 ck("accepted_native_gates",target.status==="passed"&&target.build.exit_code===0&&!target.build.wall_timeout&&target.replay.exit_code===0&&!target.replay.wall_timeout&&target.endpoint_audit.exit_code===0&&!target.endpoint_audit.wall_timeout);
 ck("accepted_one_endpoint",root.accepted_module_count===1&&root.accepted_endpoint_count===1&&target.endpoints.length===1&&eq(target.endpoints,dep.accepted_supplement.endpoints));
 ck("same_accepted_base",root.accepted_inputs.complete_required_records.git_blob===one("ORIGINAL_REQUIRED104").pin.git_blob);
 for(const p of api.complete_provider_sources){
  const s=body(p.pin),imports=s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
  const rec=p.module===dep.accepted_supplement.module?dep.accepted_supplement:dep.complete_required104_records[p.module];
  ck("provider_source_identity:"+p.module,samePin(s,p.pin)&&(rec.source?.sha256??rec.source_sha256)===p.pin.sha256);
  ck("provider_imports:"+p.module,eq(imports,rec.imports));
 }
 ck("no_synthesized_runtime_map",root.new_derived_input_map===null&&dep.accepted_supplement.new_derived_input_map===null&&api.limitations.canonical_runtime_map===null);
 ck("explicit_runtime_owner",dep.runtime_admission_obligation.owner==="root"&&dep.runtime_admission_obligation.status==="NOT_CONSTRUCTED_OR_ASSUMED_BY_THIS_SOURCE_UNIT");
 ck("logical_closure_count",eq(dep.logical_counts,{accepted_original_records:102,accepted_tail:1,accepted_carry:1,accepted_sixth_supplement:1,new_target:1,total:106}));
 ck("same_history_contract",api.actual_index_contract.anchor==="j=1+w=8+(w-7)"&&api.actual_index_contract.full_length==="Q_u.length=8+w=j+7"&&api.actual_index_contract.position_table.every(x=>x.i+x.cap_from_right===7));
 ck("minimum_width_headers",api.public_endpoints.every(e=>e.header.includes("(hw : 7≤(R 0).length)")&&e.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&e.header.includes("(hk : 0<k)")));
 ck("explicit_normalized_equations",src.includes("have low111 : L 11 2=(A 11 1+L 11 1)/10")&&src.includes("have high103 : H 10 3=(A 10 3+H 10 4)/10")&&src.includes("have high92 : H 9 2=(A 9 2+H 9 3)/10"));
 ck("no_pending_fifth_reliance",api.limitations.pending_fifth278_used===false&&api.imports.length===1);
 ck("source_only_scope",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.limitations.new_compilation===false&&api.limitations.finite_census_or_solver===false&&api.limitations.P196_verdict==="UNDECIDED");
 const failures=checks.filter(c=>!c.pass);
 return {schema:"e8-phase-nine-seventh-profile-static-checks-v1",status:failures.length?"FAIL":"PASS_STATIC_SOURCE_API_DEPENDENCY_CUSTODY_ONLY",checks,check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,source_proof_checked_by_compiler:false,mathematical_peer_status:"PENDING",finite_searches:0,compiler:0,replay:0,runtime:0,original_requests:0,opaque_reads:0,refs:0};
}
function pinText(s){const b=Buffer.from(s,"utf8");return {git_blob:createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),sha256:createHash("sha256").update(b).digest("hex"),bytes:b.length};}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const root=path.resolve(process.argv[2]||".");
 const manifest=JSON.parse(readFileSync(new URL("./VERIFY_INPUTS.json",import.meta.url),"utf8"));
 const files=manifest.files.map(f=>({...f,text:readFileSync(path.join(root,f.path),"utf8")}));
 const result=verifySeventh({files},pinText,leanSpans);
 process.stdout.write(JSON.stringify(result,null,2)+"\n");
 if(result.failed)process.exitCode=1;
}
