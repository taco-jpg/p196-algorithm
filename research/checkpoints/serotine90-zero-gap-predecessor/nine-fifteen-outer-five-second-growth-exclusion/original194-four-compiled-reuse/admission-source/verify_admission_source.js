const H=(()=>{
function utf8Bytes(text) {
  const out=[]; for (const c of text) { const p=c.codePointAt(0);
    if(p<128)out.push(p); else if(p<2048)out.push(192|(p>>>6),128|(p&63));
    else if(p<65536)out.push(224|(p>>>12),128|((p>>>6)&63),128|(p&63));
    else out.push(240|(p>>>18),128|((p>>>12)&63),128|((p>>>6)&63),128|(p&63));
  } return out;
}
function sha256Text(text) {
 const b=utf8Bytes(text),n=b.length,lo=(n*8)>>>0,hi=Math.floor(n/536870912);
 b.push(128);while(b.length%64!==56)b.push(0);
 for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);
 for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],ro=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<b.length;off+=64){
  const w=[];for(let t=0;t<16;t++)w[t]=((b[off+4*t]<<24)|(b[off+4*t+1]<<16)|(b[off+4*t+2]<<8)|b[off+4*t+3])>>>0;
  for(let t=16;t<64;t++){const a=w[t-15],z=w[t-2];w[t]=(w[t-16]+(ro(a,7)^ro(a,18)^(a>>>3))+w[t-7]+(ro(z,17)^ro(z,19)^(z>>>10)))>>>0;}
  let[a,c,d,e,f,g,h,j]=H;
  for(let t=0;t<64;t++){const t1=(j+(ro(f,6)^ro(f,11)^ro(f,25))+((f&g)^(~f&h))+K[t]+w[t])>>>0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
  [a,c,d,e,f,g,h,j].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
 }
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}

return{utf8Bytes,sha256Text};})();
const G=(()=>{
function sha1Bytes(input) {
 const n=input.length, size=Math.ceil((n+9)/64)*64;
 const data=new Uint8Array(size);data.set(input);data[n]=128;
 const bits=BigInt(n)*8n;for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(8*i))&255n);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let off=0;off<size;off+=64){
  for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let a=h0,b=h1,c=h2,d=h3,e=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}
   const temp=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=temp;
  }
  h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
 }
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlobText(text,utf8Bytes) {
 const body=utf8Bytes(text),head=utf8Bytes("blob "+body.length+"\0");
 const both=new Uint8Array(head.length+body.length);both.set(head);both.set(body,head.length);
 return sha1Bytes(both);
}
return{gitBlobText};})();
const gh=s=>G.gitBlobText(s,H.utf8Bytes),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(q,m)=>{if(!q)throw new Error(m);};const checks=[];
const check=(id,q,detail)=>{need(q,id);checks.push({id,status:"PASS",detail});};

const blob=sha=>{const s=input.blobs[sha];need(typeof s==="string"&&gh(s)===sha,"Exact input "+sha);return s;};
const ids=input.locators;const files=Object.fromEntries(Object.entries(ids).map(([k,v])=>[k,blob(v)]));
const spec=JSON.parse(files.spec), plan=JSON.parse(files.oldPlan), auth=JSON.parse(files.oldAuthorities);
const old=files.oldWrapper,cur=files.currentWrapper,source=files.helper;
const m=JSON.parse(files.manifest),om=JSON.parse(files.oldManifest);
const invs=["helperInverse","wrapperInverse","manifestInverse"].map(k=>JSON.parse(files[k]));
function fs(s){const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],s.slice(v.index,i+1<a.length?a[i+1].index:s.length)]));}
function has(s,...parts){return parts.every(p=>s.includes(p));}
const f=fs(source),ow=fs(old),cw=fs(cur);
const inverseEvidence=[];
for(const inv of invs){
 let v=inv.before;
 for(const st of inv.stages){
  need(gh(v)===st.before_git_blob,"Forward stage start");
  const pp=[];for(let i=v.indexOf(st.old);i>=0;i=v.indexOf(st.old,i+st.old.length))pp.push(i);
  need(same(pp,st.positions)&&pp.length===st.count,"Forward complete literal coverage");
  for(let i=pp.length-1;i>=0;i--)v=v.slice(0,pp[i])+st.new+v.slice(pp[i]+st.old.length);
  need(gh(v)===st.after_git_blob,"Forward stage result");
 }
 need(v===inv.after&&gh(v)===inv.after_git_blob,"Full inverse forward");
 for(const st of [...inv.stages].reverse()){
  need(gh(v)===st.after_git_blob,"Inverse stage start");
  const pp=st.positions.map((n,i)=>n+i*(st.new.length-st.old.length));
  for(let i=pp.length-1;i>=0;i--){need(v.slice(pp[i],pp[i]+st.new.length)===st.new,"Inverse literal");v=v.slice(0,pp[i])+st.old+v.slice(pp[i]+st.new.length);}
  need(gh(v)===st.before_git_blob,"Inverse stage result");
 }
 need(v===inv.before,"Whole reverse bytes");
 inverseEvidence.push({before:inv.before_git_blob,after:inv.after_git_blob,stages:inv.stages.length,occurrences:inv.stages.reduce((a,x)=>a+x.count,0),forward:true,inverse:true});
}
check("01_complete_three_inverses",same(inverseEvidence.map(x=>x.stages),[12,1,6]),inverseEvidence);
check("02_exact_sources_in_inverses",invs[0].before===files.priorAdmission&&invs[0].after===source&&
 invs[1].before===old&&invs[1].after===cur&&invs[2].before===files.oldManifest&&invs[2].after===files.manifest,"No truncated representative source");
check("03_wrapper_single_pin_only",cur===old.replace(spec.original_targets_git_blob,spec.current_targets_git_blob)&&old.split(spec.original_targets_git_blob).length===2,"Only bcf5→dd97 target constants pin changes");
check("04_all_fifteen_wrapper_bodies_exact",Object.keys(ow).length===15&&same(Object.keys(ow),Object.keys(cw))&&Object.keys(ow).every(k=>ow[k]===cw[k]),"No original restoration or validation body changed");
let constants=files.oldConstants;for(const r of spec.source_repairs)constants=constants.replaceAll(r.before,r.after);
check("05_three_source_constants_overlay",constants===files.currentConstants&&spec.source_repairs.length===3,"Exactly reviewed ae81/bdc16/e1b61 source pins; all other constants bytes unchanged");
check("06_original_core_binding",spec.original_core_git_blob===gh(old)&&spec.current_core_git_blob===gh(cur)&&spec.original_targets_git_blob===gh(files.oldConstants)&&spec.current_targets_git_blob===gh(files.currentConstants),"Original and selected current sources remain different pinned objects");
const j=source.indexOf("SPEC = json.loads(r'''"),k=source.indexOf("''')",j);
check("07_spec_literal_exact",j>=0&&same(JSON.parse(source.slice(j+"SPEC = json.loads(r'''".length,k)),spec),"The complete external authority spec equals the source literal");
check("08_original_actual_metadata",spec.source_commit===plan.original_producer?.source_commit||spec.source_commit===JSON.parse(files.oldSpec).original_producer.source_commit,"Original194 source bound");
const originalSpec=JSON.parse(files.oldSpec);
check("09_actual_carrier_pins",same(spec.raw_receipt_pins,originalSpec.original_raw_receipt_pins)&&
 spec.run_id===51881813141&&spec.job_id===160402665523&&spec.run_attempt===1&&spec.artifact.id===17887531874&&spec.artifact.bytes===1524872168&&
 spec.artifact.sha256==="fbe2aa14962c3a2e3341be19452c3ed375507380bbbe06fd9b9f8e06ebd3b63a","Saved raw receipts/metadata only; no archive acquisition");
check("10_exact_original28_selection",same(spec.selected_modules,originalSpec.compiled_modules.map(x=>x.module))&&
 same(spec.selected_product_paths,originalSpec.compiled_modules.flatMap(x=>x.product_paths))&&spec.selected_modules.length===4&&spec.selected_product_paths.length===28,"Only four logged complete builds");
check("11_missing_and_partial_partition",spec.exact_missing.length===63&&spec.missing_products.length===61&&spec.missing_receipts.length===2&&
 spec.rejected_partial_product_paths.length===2&&same([...spec.exact_missing].sort(),[...spec.missing_products,...spec.missing_receipts].sort())&&
 spec.rejected_partial_product_paths.every(x=>!spec.selected_product_paths.includes(x)&&!spec.missing_products.includes(x)),"61 missing products +2 receipts; two present failed .ilean files rejected");
check("12_unknown_runtime_bindings_not_invented",spec.original_product_records===null&&spec.original_pending_keys===null&&
 spec.actual_inventory_confirmed===false&&spec.current_candidate===null&&spec.current_base===null&&spec.current_acceptance===null,"Runtime identities come only from authenticated bytes later");
check("13_historical_agents_source",gh(files.agents)==="08af4a0f492127612e865341a43a1f9a8dc9037f"&&H.utf8Bytes(files.agents).length===4678&&spec.historical_instruction.source_commit===spec.source_commit,"Independent exact path-at-original0a6 source read");
check("14_pinned_historical_loader",has(f.load_original194_core,'if len(local) != 5:','actual != pin','loader.loader.exec_module(module)','require_original194_core(module, directory)')&&
 f.load_original194_core.indexOf("actual != pin")<f.load_original194_core.indexOf("loader.loader.exec_module(module)"),"Core plus four ordinary local helpers pinned before import; main is not run");
check("15_historical_root_separation",has(f.require_original194_core,'path.resolve(strict=True) == directory / SPEC["original_core_path"]','SPEC["original_targets_git_blob"]')&&
 has(f.validate_compiled194_original,'authorities = t.load_authorities(directory)','parser = t.load_pinned_parser(directory)','tag, nested_directory, directory, authorities, parser, state)'),"Historical validators use archived original source root, not current repaired constants");
check("16_current_wrapper_scope_guard",has(f.require_current194_core,'c is not t','SPEC["current_core_git_blob"]','expected_helpers["targets"]','c.APPLICATION_BLOBS == SPEC["current_source_blobs"]','c.APPLICATION_AUTHORITY_HELPERS == expected_authorities','c.require_application_target_pins()'),"Only current target metadata changes; old core globals remain original");
const expectedNames=["load_original194_core","require_original194_core","require_current194_core","check_original194_pin","check_original194_fingerprint","read_compiled194_original","validate_original194_failure_report","validate_original194_intake","validate_compiled194_original","check_original194_current_restore","validate_compiled194_copy_plan","snapshot_compiled194_preservation","validate_compiled194_preservation","validate_compiled194_canonical_completion"];
check("17_complete_narrow_function_set",same(Object.keys(f),expectedNames),"14 complete functions, no main or activation envelope");
check("18_readonly_source",!/\.(?:install_exact|write_bytes|write_text|write_receipt|mkdir|unlink|rename|chmod|remove|rmdir)\s*\(/.test(source)&&
 !/^import (?:subprocess|urllib|requests|os)\b/m.test(source)&&!source.includes('if __name__ == "__main__"'),"No filesystem mutation, compiler, replay or network invocation in admission helper");
const read=f.read_compiled194_original;
check("19_full_inventory_guard",has(read,'len(files) == SPEC["expected_bound_payloads"] == 18305','missing == sorted(set(missing)) == sorted(SPEC["exact_missing"])','disk == set(payload)','binding.get("custody_errors") == []'),"Exact original194 inventory; case-colliding missing aliases cannot be silently fabricated");
check("20_paths_and_members",has(read,'not Path(name).is_absolute()','".." not in Path(name).parts','set(pin) == {"bytes", "sha256"}','t.check_record(data, pin','not path.is_symlink()','path.is_dir()'),"Canonical relative paths, every original member, no symlink/special member");
check("21_original_receipts_and_sources",has(read,'for name, pin in SPEC["raw_receipt_pins"].items()','for name, pin in SPEC["fixed_files"].items()','payload[name] == t.regular_bytes(root, name)'),"Raw complete receipt and source/control binding");
check("22_original_product_inventory",has(read,'set(payload) & all_fresh == expected_present','set(SPEC["selected_product_paths"]) | set(SPEC["rejected_partial_product_paths"])','SPEC["acceptance"] not in payload','SPEC["full_imported_audits"] not in payload'),"Exactly28 reusable products plus2 rejected partials; failed acceptance not invented");
const failure=f.validate_original194_failure_report;
check("23_exact_failed_report",has(failure,'set(phases) == {"rules", "build"}','build["status"] == "failed"','build["returncode"] == 1','SPEC["failed_build"]["diagnostic_tail_git_blob"]','not report.get("endpoint_audits")'),"No FIRST or full audit phase attributed to original194");
check("24_no_complete_print_inference",has(failure,'"complete_selected_axiom_prints_available": False','All13 FIRST replays and20 full endpoint audits remain mandatory.')&&!failure.includes('matches = re.findall'),"Unavailable earlier source axiom prints are not reconstructed");
check("25_lossless_historical_stats",has(f.check_original194_fingerprint,'"mtime_ns", "ctime_ns"','type(fingerprint[k]) is int')&&has(f.validate_original194_intake,'check_original194_fingerprint('),"Historical fingerprint integer facts authenticated without comparing old machine inodes to new ones");
check("26_old266_intake",has(f.validate_original194_intake,'len(install) == 267','intake["validated_install_plan"] == intake["installed_original_files"] == install','payload[name] == selected[module][name]','all(module not in baseline for module in SPEC["modules"])'),"Full38 original authority restoration and genuine baseline");
check("27_shared_three_donors_separate_actual1359",has(f.validate_original194_intake,'module: {"donors": list(t.APPLICATION_SHARED_DONOR_TAGS)')&&
 has(f.require_original194_core,'t.APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]','t.PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]'),"No false fourth shared donor");
check("28_explicit_instruction_omission",has(f.validate_original194_intake,'omitted <= set(historical["allowed_omitted_protected_paths"])','== {"AGENTS.md"}','name == "AGENTS.md"','t.check_record(raw, identity, "Original194 authenticated intake instruction")','"archive_member_present": False'),"Only exact historical AGENTS path can be omitted; dual source/intake identity required");
check("29_complete_original_nested_views",has(f.validate_compiled194_original,'{prefix + name for name in nested}','payload[prefix + name] == data','selected_old = t.validate_selected_inputs(bundles, results, parser)'),"Full old uniform/history/centralone/actual1359 authorities reused");
check("30_pending_keys_never_accepted",has(f.validate_compiled194_original,'keys[module] = t.replay_key(','"accepted_module_keys_added": {}','"first_replay_required_modules": list(SPEC["modules"])','"entries_added": 0, "entries_synthesized": 0'),"Derive actual original object/trace keys only as pending");
check("31_two_partial_ileans_rejected",has(f.validate_compiled194_original,'not (set(products) & set(SPEC["rejected_partial_product_paths"]))','"rejected_partial_products": {','name: t.record(payload[name]) for name in SPEC["rejected_partial_product_paths"]'),"Preserve rejected identities as diagnostics only");
check("32_current_full_manifest_exact",has(f.check_original194_current_restore,'current_manifest == expected_manifest','expected_manifest["restorer_source_git_blob"]','expected_manifest["authority_helper_blobs"][target_path]','current_manifest == c.expected_manifest('),"Entire current manifest, not just selected fields, must match the precise overlay");
check("33_current_old_authorities_preserved",has(f.check_original194_current_restore,'"original_bindings", "original_raw_receipts", "original_producer_histories"','current_intake[name] == validated["intake"][name]','current_intake["authority_helpers"] == expected_helpers'),"Only current helper-target record differs from historical restored source authority");
check("34_current_real266_fingerprints",has(f.check_original194_current_restore,'len(current_intake["installed_dependency_fingerprints"]) == 266','t.installed_file_fingerprint(root, name) == fingerprint','t.regular_bytes(root, t.LEDGER) == validated["ledger_raw"]'),"Current old-product stats and actual bytes match the restoration");
check("35_current_full_source_and_imported_contracts",has(f.check_original194_current_restore,'c.declared_audits(module, raw) == c.APPLICATION_SOURCE_AUDITS[module]','c.require_application_audit_contract(current_manifest, module, raw)','for row in current_manifest["imported_audit_inputs"]','validated["payload"][validated["manifest"]["registry_path"]]'),"All13 source/import/full audit/registry identities preserved");
check("36_copy_plan_all91_absent",has(f.validate_compiled194_copy_plan,'for module in SPEC["modules"]','not t.safe_path(root, name).exists() and not t.safe_path(root, name).is_symlink()','len(validated["selected_products"]) == 28','t.LEDGER not in validated["selected_products"]','"ledger_write_permitted": False, "source_write_permitted": False'),"Exactly28 eligible original bytes returned; no writes or accepted key");
check("37_new294_real_epoch",has(f.snapshot_compiled194_preservation,'fingerprints[name] = t.installed_file_fingerprint(root, name)','len(fingerprints) == 294','len(remaining) == 63','"historical_original194_after294_claimed": False'),"Actual new294 before snapshot, never an invented original194 after snapshot");
check("38_current_source_identity_in_snapshot",has(f.snapshot_compiled194_preservation,'"current_source_commit": current_intake["carrier_commit"]','"current_base_commit": current_manifest["base_commit"]','"current_manifest_record": c.record(')&&
 has(f.validate_compiled194_canonical_completion,'c.validate_report(report, snapshot["current_source_commit"])','report["base"] == current_manifest["base_commit"] == snapshot["current_base_commit"]'),"Canonical completion binds the exact continuation source/base/manifest epoch");
const pres=f.validate_compiled194_preservation;
check("39_preserve_all294_bytes_stats",has(pres,'len(accepted) == 266','len(pending) == 28','t.installed_file_fingerprint(root, name) == fingerprint','t.check_record(t.regular_bytes(root, name), identity'),"No reused accepted or compiled product may be regenerated");
check("40_before63_absent_and_baseline",has(pres,'raw == validated["ledger_raw"] and final == baseline','all(m not in baseline for m in SPEC["modules"])','if module not in SPEC["selected_modules"]:'),"All pending entries absent and all nine unfinished product sets absent");
check("41_after357_and_same_four_keys",has(pres,'len(final_products) == 357','new_keys[module] == key','set(final) == set(baseline) | set(new_keys)','all(final[module] == key for module, key in baseline.items())'),"Final product coverage and exact ledger extension; no synthetic union");
const end=f.validate_compiled194_canonical_completion;
check("42_canonical13_first20_full_audits",has(end,'replay["module_count"] == replay["requested_replay_count"] == 13','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','report["phases"]["axioms"]["endpoint_entries_checked"] == 20','replay["accepted_module_keys"] == after["final_new_module_keys"]'),"Every target still needs its first official replay and selected full audit");
check("43_no_four_rebuild_and_imported_boundary",has(end,'for module in SPEC["selected_modules"]','("Built ", "Rebuilt ", "Building ", "Compiling ")','"full_imported_example_acceptance": "THIRTEEN_FILES_TWENTY_FULL_EXAMPLES_STILL_REQUIRED"'),"Preservation and log guard forbid original4 recompilation; imported20 remains separate");
check("44_full_public20_and373_exact",same(m.audit_public_types,om.audit_public_types)&&same(m.audit_result_types,om.audit_result_types)&&
 same(m.audit_explicit_argument_counts,om.audit_explicit_argument_counts)&&same(m.imported_audit_inputs,om.imported_audit_inputs)&&
 m.endpoints.length===20&&Object.values(m.audit_explicit_argument_counts).reduce((a,b)=>a+b,0)===373,"No changed hypothesis, output field, endpoint or full imported type");
check("45_all37_manifest_fields_accounted",Object.keys(m).length===37&&same(Object.keys(m),Object.keys(om))&&m.base_commit===null&&
 Object.keys(m).filter(k=>!same(m[k],om[k])).sort().join(",")==="authority_helper_blobs,base_commit,restorer_source_git_blob,targets","Four top-level fields / six literal leaves only");
check("46_original_resources_unchanged",same(m.resource_limits,om.resource_limits)&&m.resource_limits.native_wall_seconds===1800&&m.resource_limits.restore_wall_seconds===300&&
 m.resource_limits.imported_audit_wall_seconds===900&&m.resource_limits.audit_file_wall_seconds===60&&m.resource_limits.virtual_memory_kib===8388608,"No new resource or scope relaxation");
const importMap={...auth.accepted_imports,...Object.fromEntries(m.targets.map(x=>[x.module,x.imports]))};
const selectedClosures={};
for(const root of spec.selected_modules){
 const seen=new Set(),todo=[root],oldSet=new Set();
 while(todo.length){const q=todo.pop();if(seen.has(q))continue;seen.add(q);
  need(Object.hasOwn(importMap,q),"Unresolved selected import "+q);
  for(const d of importMap[q]){if(d==="Std"||d==="Lean")continue;
   need(!spec.modules.includes(d),"A reused original depends on an unbuilt fresh module");
   need(auth.accepted_modules.includes(d),"Selected import lacks old authority");
   oldSet.add(d);todo.push(d);
  }
 }
 selectedClosures[root]=[...oldSet].sort();
}
check("47_selected_dependency_closure_is_old_only",spec.selected_modules.every(x=>same(selectedClosures[x],[...auth.compiled_four_dependency_closures[x]].sort()))&&
 same(spec.selected_modules.map(x=>selectedClosures[x].length),[22,10,10,1]),selectedClosures);
const called=[...source.matchAll(/\b((?:check|read|validate|require|snapshot|load)_\w*194\w*)\s*\(/g)].map(x=>x[1]);
check("48_all_local_admission_calls_defined",called.every(n=>Object.hasOwn(f,n)),[...new Set(called)].sort());
check("49_no_old_scope_tokens",!source.includes("190")&&!source.includes('SPEC["failed_module"]')&&!source.includes("EXACT42")&&!source.includes("EXACT280"),"No obsolete six-build / single-failed-module guard remains");
function lexicalBalanced(s){
 let mode=null,quote=null,stack=[];
 for(let i=0;i<s.length;i++){
  if(mode==="comment"){if(s[i]==="\n")mode=null;continue;}
  if(mode==="triple"){if(s.slice(i,i+3)===quote.repeat(3)){mode=null;i+=2;}else if(s[i]==="\\")i++;continue;}
  if(mode==="quote"){if(s[i]==="\\"){i++;continue;}if(s[i]===quote)mode=null;continue;}
  if(s[i]==="#"){mode="comment";continue;}
  if(s[i]==="'"||s[i]==='"'){quote=s[i];if(s.slice(i,i+3)===quote.repeat(3)){mode="triple";i+=2;}else mode="quote";continue;}
  if("([{".includes(s[i]))stack.push(s[i]);
  else if(")]}".includes(s[i])){const want={")":"(","]":"[","}":"{"}[s[i]];if(stack.pop()!==want)return false;}
 }
 return (!mode||mode==="comment")&&stack.length===0;
}
check("50_source_lexical_structure",lexicalBalanced(source)&&!source.includes("\t")&&!source.includes("___PLACEHOLDER___"),"Complete quotes/brackets and uniform indentation characters; not a Python AST or execution claim");
return{schema:"p196-original194-four-compiled-source-author-static-v1",status:"PASS_SOURCE_ONLY_RUNTIME_UNEXECUTED",check_count:checks.length,checks,
 inverseEvidence,input_identities:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,{git_blob:gh(v),utf8_bytes:H.utf8Bytes(v).length,sha256:H.sha256Text(v)}])),
 scope:spec.scope,boundaries:{python_or_lean_executed:false,artifact_acquired:false,provider_log_acquired:false,refs_changed:false,original_product_identities_unbound:true,base_commit:null}};
