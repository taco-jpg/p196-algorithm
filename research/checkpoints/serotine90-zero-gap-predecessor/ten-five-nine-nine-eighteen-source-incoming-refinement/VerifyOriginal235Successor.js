"use strict";

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}

function pyConstants(src){
  const out={},matches=[...src.matchAll(/^(APPLICATION_[A-Z_]+) = /gm)];
  for(let i=0;i<matches.length;i++){const m=matches[i],end=i+1<matches.length?matches[i+1].index:src.length;out[m[1]]=JSON.parse(src.slice(m.index+m[0].length,end).trim());}
  return out;
}
function coreExports(core,constants){
  const names=new Set(Object.keys(constants));
  for(const m of core.matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Za-z_]\w*) =)/gm))names.add(m[1]||m[2]);
  for(const m of core.matchAll(/for _name in \(([\s\S]*?)\):\n[ ]+globals\(\)\[_name\]/g))
    for(const n of m[1].matchAll(/"([^"]+)"/g))names.add(n[1]);
  return names;
}
const H = {gitBlob,utf8,topDecl,splitHeader};
const pair = function runPair(before,after,stages){let f=before;for(const s of stages){if(H.gitBlob(f)!==s.before_git_blob)throw Error("stage before "+s.label);for(const p of [...s.positions].reverse()){if(f.slice(p,p+s.old_text.length)!==s.old_text)throw Error("stage old "+s.label);f=f.slice(0,p)+s.new_text+f.slice(p+s.old_text.length);}if(H.gitBlob(f)!==s.after_git_blob)throw Error("stage after "+s.label);}if(f!==after)throw Error("full forward");let b=after;for(const s of [...stages].reverse()){if(H.gitBlob(b)!==s.after_git_blob)throw Error("reverse before");const delta=s.new_text.length-s.old_text.length,pos=s.positions.map((p,i)=>p+i*delta);for(const p of [...pos].reverse()){if(b.slice(p,p+s.new_text.length)!==s.new_text)throw Error("inverse new "+s.label);b=b.slice(0,p)+s.old_text+b.slice(p+s.new_text.length);}if(H.gitBlob(b)!==s.before_git_blob)throw Error("reverse after");}if(b!==before)throw Error("full inverse");return true;};
const pythonFunction = function pyfn(src,n){const m=new RegExp("^def "+n+"\\(","m").exec(src);if(!m)throw Error(n);const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;const e=r.exec(src);return src.slice(m.index,e?.index??src.length);};
const constantsFrom = function pyConstants(source){
 const ms=[...source.matchAll(/^([A-Z_0-9]+)\s*=\s*/gm)],out={};
 for(let i=0;i<ms.length;i++){const m=ms[i],raw=source.slice(m.index+m[0].length,ms[i+1]?.index??source.length).trim();out[m[1]]=JSON.parse(raw);}
 return out;
};
function canonical(x) { if (Array.isArray(x)) return x.map(canonical); if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])); return x; }
function equal(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function occurrences(s,t){return s.split(t).length-1;}
function dictionaryBlock(s,marker){
 const at=s.indexOf(marker); if(at<0)throw Error("Missing block "+marker);
 let i=s.indexOf("{",at),start=i,depth=0;
 while(i<s.length){const ch=s[i];
  if(ch==='"'||ch==="'"){const quote=ch,delim=s.slice(i,i+3)===quote.repeat(3)?quote.repeat(3):quote;i+=delim.length;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s.slice(i,i+delim.length)===delim){i+=delim.length;break;}i++;}continue;}
  if(ch==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}
  if(ch==="{")depth++;else if(ch==="}"){depth--;if(!depth)return s.slice(start,i+1);}i++;}
 throw Error("Unclosed block "+marker);
}
function dictionaryKeys(s,marker){
 const b=dictionaryBlock(s,marker),out=[];let depth=0,i=0;
 while(i<b.length){const ch=b[i];
  if(ch==='"'||ch==="'"){const q=ch;let j=i+1;while(j<b.length){if(b[j]==="\\"){j+=2;continue;}if(b[j]===q)break;j++;}let k=j+1;while(/\s/.test(b[k]||"")&&k<b.length)k++;if(depth===1&&b[k]===":")out.push(b.slice(i+1,j));i=j+1;continue;}
  if(ch==="{")depth++;if(ch==="}")depth--;i++;}
 return out;
}
function audit(input){
 const checks=[];function check(name,condition,detail=null){if(!condition)throw Error("FAIL: "+name);checks.push({name,status:"PASS",detail});}
 const files=input.inverse.files,pins=input.selected_pins,body=n=>files[n].after,oldBody=n=>files[n].before;
 const spec=JSON.parse(body("compiled223-admission-spec.json")),oldSpec=JSON.parse(oldBody("compiled223-admission-spec.json"));
 const c=constantsFrom(body("target_constants.py")),beforeConstants=constantsFrom(oldBody("target_constants.py"));
 const manifest=JSON.parse(body("candidate-inputs.json")),oldManifest=JSON.parse(oldBody("candidate-inputs.json"));
 const admission=body("admit_compiled223.py"),runner=body("resume_compiled223.py"),core=body("restore_inputs.py"),checkSource=body("check.py"),preflight=body("preflight.py"),collector=body("collect_evidence.py"),workflow=body("workflow.yml");
 check("exact twelve file set",equal(Object.keys(files).sort(),Object.keys(input.baseline_index.runtime_files).sort()));
 let stages=0,positions=0;
 for(const[name,f]of Object.entries(files)){
  check("baseline identity "+name,H.gitBlob(f.before)===f.before_git_blob&&f.before_git_blob===input.baseline_index.runtime_files[name].git_blob);
  check("current identity "+name,H.gitBlob(f.after)===f.after_git_blob&&f.after_git_blob===pins[name]);
  check("whole forward/inverse "+name,pair(f.before,f.after,f.stages));
  stages+=f.stages.length;positions+=f.stages.reduce((n,x)=>n+x.positions.length,0);
 }
 check("full journal counts",stages===110&&positions===165,{stages,positions});
 check("exact corrected runner four spans",pair(input.runner_correction.before,input.runner_correction.after,input.runner_correction.stages)&&input.runner_correction.after===runner&&input.runner_correction.selected_pin===pins["resume_compiled223.py"]);
 check("no accidental historical IDs",!Object.values(files).some(f=>/original(?:778|775|771)|3fb33afcb1284ce86392a11/.test(f.after)));
 check("unchanged registry and imported runner",body("registry.json")===oldBody("registry.json")&&body("run_imported_audits.py")===oldBody("run_imported_audits.py"));
 check("exact source two replacements",spec.source_repairs.length===2&&equal(spec.source_repairs.map(r=>[r.original_source,r.current_source]),[["592998463bf78db2cf24dadb191c16ffbb95f2d3","b5d408f8a0363e0c9214bf73bd27c507666208b2"],["d227c29e8c35dca0dee762da684d0b71e40367e7","d9d1b930c997cff1b16d0fdfd2bed1e2713266f6"]]));
 const expectedConstants=JSON.parse(JSON.stringify(beforeConstants));for(const r of spec.source_repairs)expectedConstants.APPLICATION_BLOBS[r.module]=r.current_source;
 check("all non-source target data exact",equal(c,expectedConstants));
 check("all18/29/321 target scope",c.APPLICATION_MODULES.length===18&&c.APPLICATION_AUDITS.length===29&&Object.values(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===321);
 check("complete public result map",equal(Object.keys(c.APPLICATION_PUBLIC_TYPES).sort(),Object.keys(c.APPLICATION_RESULT_TYPES).sort())&&equal(Object.keys(c.APPLICATION_PUBLIC_TYPES).sort(),c.APPLICATION_AUDITS.slice().sort()));
 let sourceEndpointCount=0;
 for(const module of c.APPLICATION_MODULES){
  const source=input.source_bodies[module],aud=input.audit_bodies[module],row=c.APPLICATION_IMPORTED_AUDIT_INPUTS.find(x=>x.module===module);
  check("source Git "+module,H.gitBlob(source.body)===source.git_blob&&source.git_blob===c.APPLICATION_BLOBS[module]);
  check("audit Git "+module,H.gitBlob(aud.body)===aud.git_blob&&aud.git_blob===row.git_blob);
  const imports=source.body.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
  check("literal imports "+module,equal(imports,c.APPLICATION_IMPORTS[module]));
  check("topological fresh DAG "+module,imports.every(dep=>!c.APPLICATION_MODULES.includes(dep)||c.APPLICATION_MODULES.indexOf(dep)<c.APPLICATION_MODULES.indexOf(module)));
  check("full audit count "+module,(aud.body.match(/^example\b/gm)||[]).length===row.endpoints.length);
  for(const endpoint of row.endpoints){
   const header=c.APPLICATION_PUBLIC_TYPES[endpoint],example=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example"),parsed=H.splitHeader(header);
   check("full source header "+endpoint,occurrences(source.body,header+" := by")===1);
   check("full imported header "+endpoint,occurrences(aud.body,example+" := by")===1);
   check("full arguments/result "+endpoint,parsed.args.length===c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]&&parsed.result===c.APPLICATION_RESULT_TYPES[endpoint]);
   sourceEndpointCount++;
  }
 }
 check("full29 source/imported pairs",sourceEndpointCount===29);
 check("actual3 accepted imports",equal(c.APPLICATION_IMPORTED_MODULES,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]));
 check("selected11 dependency closure",spec.selected_modules.length===11&&spec.selected_modules.every(m=>c.APPLICATION_IMPORTS[m].every(d=>!c.APPLICATION_MODULES.includes(d)||spec.selected_modules.includes(d))));
 const products=input.inventory.target_rows.flatMap(r=>r.products),present=input.inventory.target_rows.filter(r=>r.complete).flatMap(r=>r.products),col=JSON.parse(input.original235_collector_raw);
 check("original235 full126 target inventory",products.length===126&&new Set(products).size===126);
 check("eleven complete77 selected",equal(spec.selected_product_paths,present)&&spec.selected_product_paths.length===77&&new Set(spec.selected_product_paths).size===77);
 check("two partial ilean explicitly rejected",equal(spec.rejected_partial_product_paths,input.inventory.rejected_partial_product_paths)&&spec.rejected_partial_product_paths.length===2&&spec.rejected_partial_product_paths.every(x=>x.endsWith(".ilean")&&!present.includes(x)));
 check("missing50 is47 products+3 receipts",col.copied_files===21867&&col.missing.length===50&&col.missing.filter(x=>x.startsWith("lean/")).length===47&&col.missing.filter(x=>!x.startsWith("lean/")).length===3&&equal(col.custody_errors,[]));
 check("original binding partition",equal(spec.original235.expected_missing,col.missing)&&equal(spec.original235.expected_custody_errors,col.custody_errors)&&spec.original235.expected_bound_payloads===col.copied_files);
 check("all126 paths fully partitioned",equal(products.slice().sort(),[...present,...spec.rejected_partial_product_paths,...spec.missing_original_products].sort()));
 check("remaining7 builds49",spec.modules.filter(m=>!spec.selected_modules.includes(m)).length===7&&126-77===49);
 check("315+77=392/final441",equal(spec.continuation_scope,{reused_compiled_modules:11,reused_compiled_products:77,remaining_build_modules:7,remaining_build_products:49,first_official_replays:18,source_audit_endpoints:29,imported_examples:29,imported_files:18,explicit_arguments:321,before_products:392,final_products:441}));
 check("historical235 before336 remains distinct",spec.historical235_scope.before_products===336&&spec.historical235_scope.prior_compiled_products===21);
 check("all pending raw identities NULL",Object.values(spec.report_review.selected_product_records).every(x=>x===null)&&Object.values(spec.report_review.original_pending_module_keys).every(x=>x===null));
 const receipts=JSON.parse(input.original235_receipt_pins_raw),report=JSON.parse(input.original235_report_raw);
 check("raw235 report exact Git/length",H.gitBlob(input.original235_report_raw)==="841c923d338c3d4d2ec32c1e566534baf0928a3c"&&H.utf8(input.original235_report_raw).length===833875);
 check("all six actual raw receipt pins",equal(spec.original235.raw_receipt_pins,receipts.pins)&&Object.keys(receipts.pins).length===6);
 const projection=Object.fromEntries(["schema","status","source_commit","mode","base","toolchain","verification_script_sha256","verification_support_sha256","allowed_axioms","requested_build_modules","requested_audit_projects","phases","errors"].map(k=>[k,report[k]]));projection.endpoint_audits=report.endpoint_audits||{};
 check("exact failed report projection",equal(spec.report_review.observed_projection,projection)&&equal(spec.report_review.known_build_phase,report.phases.build));
 check("no original replay/audit acceptance",report.status==="failed"&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1&&equal(Object.keys(report.phases).sort(),["build","rules"]));
 const origManifest=JSON.parse(input.original235_bound_manifest_raw);
 check("exact actual235 bound manifest",H.gitBlob(input.original235_bound_manifest_raw)==="93942db47c59f577b45249eb763faefddbd8fb4e"&&origManifest.base_commit===spec.original235.base_commit&&equal(origManifest.targets.map(x=>x.module),spec.original_modules));
 for(const row of input.actual235_runtime_bindings)check("actual235 Git source route "+row.name,H.gitBlob(input.actual235_runtime_bodies[row.name])===row.pin&&H.utf8(input.actual235_runtime_bodies[row.name]).length===row.bytes&&spec.original235_fixed_files[row.path]===row.pin);
 check("archived331b exact source",spec.historical223_admission.git_blob===files["admit_compiled223.py"].before_git_blob&&spec.historical223_admission.spec_git_blob===files["compiled223-admission-spec.json"].before_git_blob);
 for(const name of ["original231","original223","original218","original215","original211","original208","reader_authority"])check("immutable historical descriptor "+name,equal(spec[name],oldSpec[name]));
 check("historical235 physical transport equals original old future",equal(spec.historical235_carrier,oldSpec.future_carrier));
 check("original235 source map equals actual prior current",equal(spec.original_source_blobs,oldSpec.current_source_blobs)&&equal(spec.original_source_blobs,beforeConstants.APPLICATION_BLOBS));
 check("new current map matches target constants",equal(spec.current_source_blobs,c.APPLICATION_BLOBS));
 check("archived non-main admission and no global substitution",admission.includes('historical = _load_exact(directory, row["path"], row["git_blob"],')&&admission.includes('prior = historical.validate_original223(nested, prior_core)')&&!/historical\.main\(/.test(admission)&&!/[.]SPEC\[[^\n]*\]\s*=\s*[^=]/.test(admission));
 const ar=pythonFunction(admission,"read_future_carrier");
 check("one original235 plus exact archived nested validation",occurrences(ar,"_read_bound_directory(")===1&&occurrences(ar,"historical.read_future_carrier(")===1&&ar.includes('"inner231": nested["carrier"]')&&ar.includes('"inner223": nested["directory"]'));
 check("full original235 view chain",spec.future_carrier.original231_view==="original/compiled231-carrier/"&&["original223_view","original218_view","original215_view","original211_view","original208_view"].every(k=>spec.future_carrier[k]===spec.future_carrier.original231_view+oldSpec.future_carrier[k]));
 const preparedKeys=dictionaryKeys(pythonFunction(admission,"validate_original235_prefix"),"expected_preparation =");
 const originalPreparedKeys=dictionaryKeys(pythonFunction(oldBody("resume_compiled223.py"),"expected_preparation"),"return ");
 check("historical preparation full field correspondence",equal(preparedKeys.slice().sort(),originalPreparedKeys.slice().sort()));
 const historicalSnapshotKeys=dictionaryKeys(pythonFunction(admission,"validate_original235_prefix"),"expected_snapshot =");
 const originalSnapshotKeys=dictionaryKeys(pythonFunction(oldBody("admit_compiled223.py"),"snapshot_preservation"),"return ");
 check("historical336 snapshot full field correspondence",equal(historicalSnapshotKeys.slice().sort(),originalSnapshotKeys.slice().sort()));
 const historicalPrefixKeys=dictionaryKeys(pythonFunction(admission,"validate_original235_prefix"),"expected_prefix =");
 const originalWrittenPrefixKeys=dictionaryKeys(pythonFunction(oldBody("resume_compiled223.py"),"main"),"receipt =");
 check("historical prefix full written field correspondence",equal(historicalPrefixKeys.slice().sort(),originalWrittenPrefixKeys.slice().sort()));
 check("historical raw prefix authentication",admission.includes('SPEC["original235"]["raw_receipt_pins"][name]')&&admission.includes('"status": "EXACT336_FINGERPRINTS_BEFORE_NATIVE"')&&admission.includes('"historical_after336_stats_claimed": False'));
 const newReceiptKeys=dictionaryKeys(pythonFunction(admission,"validate_original235"),"receipt =");
 const refs=[...pythonFunction(runner,"expected_preparation").matchAll(/v\["receipt"\]\["([^"]+)"\]/g)].map(m=>m[1]);
 check("all current preparation receipt references resolve",refs.every(k=>newReceiptKeys.includes(k))&&refs.length===7,refs);
 check("current392 snapshot flag consistency",pythonFunction(admission,"snapshot_preservation").includes('"historical_original235_after336_claimed": False')&&pythonFunction(admission,"validate_preservation").includes('snapshot["historical_original235_after336_claimed"] is False'));
 check("no partial admission before installation",pythonFunction(admission,"validate_copy_plan").includes('not (set(validated["selected_products"]) & set(SPEC["rejected_partial_product_paths"]))')&&pythonFunction(admission,"validate_copy_plan").includes('for module in SPEC["modules"]:'));
 check("all18 genuine ledger keys absent before",pythonFunction(admission,"validate_original235").includes('all(module not in parent["ledger"] for module in SPEC["modules"])'));
 check("one live prepare restore admit",occurrences(pythonFunction(runner,"main"),"load_context(")===1&&runner.includes("verified_context=context")&&core.includes('verified_context["current"].main is main'));
 check("fresh phase-aware after entry points",runner.includes("after_native=after")&&runner.includes('after_native=mode == "after"')&&pythonFunction(admission,"check_current_restore").includes('current_ledger == {**validated["ledger"], **new_keys}'));
 check("all392 byte/stat preservation",pythonFunction(admission,"validate_preservation").includes("len(accepted) == 315 and len(pending) == 77")&&pythonFunction(admission,"validate_preservation").includes('old.installed_file_fingerprint(root, name) == fingerprint'));
 check("all18 FIRST/full29 canonical guards",pythonFunction(admission,"validate_canonical_completion").includes('replay["module_count"] == replay["requested_replay_count"] == 18')&&pythonFunction(admission,"validate_canonical_completion").includes('report["phases"]["axioms"]["endpoint_entries_checked"] == 29'));
 check("all49 absent before final441",pythonFunction(admission,"snapshot_preservation").includes("len(remaining) == 49")&&pythonFunction(admission,"validate_canonical_completion").includes("ALL49_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER"));
 const runnerPins=JSON.parse(dictionaryBlock(runner,"PINS ="));
 check("runner exact three helper pins",equal(runnerPins,{"restore_inputs.py":pins["restore_inputs.py"],"admit_compiled223.py":pins["admit_compiled223.py"],"target_constants.py":pins["target_constants.py"]}));
 check("correct compatibility filenames",occurrences(runner,'load_exact(packet, "admit_compiled223.py",')===1&&runner.includes('PINS["admit_compiled223.py"]')&&!runner.includes("admit_compiled235.py"));
 const expectedManifest=JSON.parse(JSON.stringify(oldManifest));expectedManifest.targets.forEach(r=>r.source_git_blob=c.APPLICATION_BLOBS[r.module]);expectedManifest.authority_helper_blobs[spec.packet+"/target_constants.py"]=pins["target_constants.py"];expectedManifest.restorer_source_git_blob=pins["restore_inputs.py"];expectedManifest.source_peer_indexes.push(input.original_source_peers.full_return,input.original_source_peers.raw_return);
 check("complete39 field NULL manifest projection",Object.keys(manifest).length===39&&equal(manifest,expectedManifest)&&manifest.base_commit===null);
 check("all original ordering preserved",equal(manifest.ownership_files,oldManifest.ownership_files)&&equal(manifest.donors,oldManifest.donors)&&equal(manifest.retained_not_imported_modules,oldManifest.retained_not_imported_modules));
 check("all original resources preserved",equal(manifest.resource_limits,oldManifest.resource_limits)&&equal(spec.resources,oldSpec.resources));
 const coreFns=[...oldBody("restore_inputs.py").matchAll(/^def ([^(]+)\(/gm)].map(m=>m[1]);const changedCore=["require_application_target_pins","expected_manifest","main"];
 for(const name of coreFns.filter(x=>!changedCore.includes(x)))check("inherited CORE function "+name,pythonFunction(core,name)===pythonFunction(oldBody("restore_inputs.py"),name));
 for(const name of ["require","git_blob","_valid_pin","_load_exact","load_reader_authority","_read_bound_directory","report_projection","check_current_restore"])check("unchanged admission function "+name,pythonFunction(admission,name)===pythonFunction(oldBody("admit_compiled223.py"),name));
 const companionPins=JSON.parse(dictionaryBlock(workflow,"          pins="));
 check("workflow all six exact companion pins",Object.keys(companionPins).length===6&&Object.entries(companionPins).every(([n,p])=>p===pins[n]));
 check("workflow exact admission/spec dependencies",workflow.includes(pins["admit_compiled223.py"])&&workflow.includes(pins["compiled223-admission-spec.json"]));
 check("workflow only one actual235 artifact download",occurrences(workflow,"uses: actions/download-artifact@v4")===1&&workflow.includes("(17906271179,51931218188,160560451804,1)")&&!workflow.includes("(17904017415,51926415481,160545310905,1)"));
 const sparse=s=>s.split("          sparse-checkout: |\n")[1].split("      - name:")[0];
 check("all23 sparse patterns exact",sparse(workflow)===sparse(oldBody("workflow.yml"))&&sparse(workflow).trim().split("\n").length===23);
 check("fixed limits and seriality",workflow.includes("timeout-minutes: 60")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"')&&occurrences(workflow,"ulimit -v 8388608")===occurrences(oldBody("workflow.yml"),"ulimit -v 8388608")&&workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes("timeout 300 python3 -B")&&workflow.includes("timeout 900 python3 -B"));
 check("no new canonical invocations",occurrences(workflow,"tools/verify.py --changed")===1&&occurrences(workflow,"prepare_restore_admit")===1&&occurrences(workflow,"run_imported_audits.py\n")===1);
 check("exact current392/441 checker",checkSource.includes('resumed["preserved_before_native_products"] == 392')&&checkSource.includes('resumed["current_final_products"] == 441')&&checkSource.includes('"original_failed235_admission": continuation["original235"]'));
 check("collector one outer235 hardlinked copy",collector.includes('carrier_prefix = "original/compiled235-carrier/"')&&collector.includes('"original231": carrier_prefix + carrier_spec["original231_view"]')&&collector.includes("link_original=True")&&collector.includes('copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)'));
 check("collector old report exact route",collector.includes('original = admission.SPEC["original235"]')&&collector.includes('original_report_path = carrier_directory / original_report_name')&&collector.includes('"artifact_relative_path": carrier_prefix + original_report_name'));
 check("raw current export completely unchanged",collector.slice(collector.indexOf("# Export current native authority"))===oldBody("collect_evidence.py").slice(oldBody("collect_evidence.py").indexOf("# Export current native authority")));
 check("failure receipt retained",collector.includes('failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"'));
 const allowedPins=new Set();for(const f of Object.values(files))for(const m of f.before.matchAll(/\b(?:[0-9a-f]{40}|[0-9a-f]{64})\b/g))allowedPins.add(m[0]);for(const s of [JSON.stringify(spec),JSON.stringify(pins),JSON.stringify(input.original_source_peers)])for(const m of s.matchAll(/\b(?:[0-9a-f]{40}|[0-9a-f]{64})\b/g))allowedPins.add(m[0]);
 for(const[name,f]of Object.entries(files))check("no unexplained hash token "+name,[...f.after.matchAll(/\b(?:[0-9a-f]{40}|[0-9a-f]{64})\b/g)].every(m=>allowedPins.has(m[0])));
 check("all future current activation fields stay NULL",spec.base_commit===null&&manifest.base_commit===null&&input.actions.native===false&&input.actions.provider===false&&input.actions.archive===false&&input.actions.ref===false);
 return {schema:"p196-original235-successor18-author-result-v1",status:"SOURCE_CHECKS_PASSED_NATIVE_PENDING",check_count:checks.length,checks,full_file_pairs:12,full_inverse_stages:stages,full_inverse_positions:positions,scope:input.inverse.scope,selected_pins:pins,limitations:["No Python, Lean, provider, archive or native execution occurred.","All77 raw pending-product identities and SAME-object keys remain unknown until the one normal authenticated original235 intake.","Historical336 and current392 full-stat epochs are distinct; no historical after snapshot is invented.","Source checks and independent peer do not assert native acceptance."]};
}
return audit(input);
