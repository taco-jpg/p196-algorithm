function checkNative34AdopterPacket(d,H){
 const checks=[],findings=[],eq=(a,b,label)=>{const pass=H.equal(a,b);checks.push({label,pass});if(!pass)findings.push({label,actual:a,expected:b});},ok=(x,label)=>eq(!!x,true,label);
 const read=k=>{const w=d[k];ok(w&&typeof w.raw==="string"&&w.pin,"whole wrapper "+k);if(!w?.raw)throw Error("missing "+k);eq(H.textPin(w.raw),w.pin,"whole-byte identity "+k);return JSON.parse(w.raw);};
 const B=read("bindings"),P=read("plan"),O=read("observation"),OI=read("observer_input"),R=read("member_readback"),OR=read("observer_receipt"),IP=read("input_map"),pool=read("prior_providers"),ledger=read("prior_consumption"),adoption=read("prior_adoption"),peer=read("observer_peer"),pre=read("preflight_checks");
 for(const k of ["source","prior_source","deriver","preflight","observer","prior_bindings"]){ok(typeof d[k]?.raw==="string","complete source or contract "+k);eq(H.textPin(d[k].raw),d[k].pin,"whole source or contract bytes "+k);}
 for(const [k,p]of Object.entries(IP.documents)){eq(d[k].pin,p,"input-map immutable identity "+k);eq(H.textPin(d[k].raw),p,"whole actual input wrapper "+k);}
 eq([IP.input_schema,IP.actual_adopter_invocations_by_author],["P196_FINITE196_NATIVE34_ADOPTION_BUILDER_INPUT_V1",0],"actual input contract is prepare-only");
 eq([B.plan,B.observer,B.observer_schema,B.observer_peer],[d.plan.pin,d.observer.pin,d.observer_schema.pin,d.observer_peer.pin],"current exact observer tuple");
 for(const k of ["observation","observer_input","member_readback","custody","physical_stage_readback","observer_receipt","observer_entry","original_log_receipt","original_log_entry","raw_tree_metadata"])eq(B.actual_evidence[k],d[k].pin,"exact actual evidence "+k);
 eq(peer.subject,{source:B.observer,plan:B.plan,schema:B.observer_schema,interface:B.observer_interface},"distinct observer peer exact subjects");
 eq([peer.status,peer.comparisons,peer.findings],["CLOSED_CURRENT_BYTE_OBSERVER_STATIC_BINDING",304,[]],"Root closed complete current observer review");
 eq([OR.actual_observer_invocations,OR.completed_observer_invocations,OR.valid_observations,OR.actual_compiler_invocations,OR.actual_original_endpoint_requests,OR.actual_adopter_invocations],[1,1,1,0,0,0],"current observer one complete valid result and no other entry");
 eq([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.valid_results,B.observer_execution.original_job_log_requests],[1,1,1,1],"truthful bound current observer and log accounting");
 eq(B.current_native34_publication_history,P.current_publication_history,"whole actual publication history literal");
 eq([B.current_native34_publication_history.publisher_invocations,B.current_native34_publication_history.actual_native_activations],[1,1],"publisher1 native1 actual history");
 eq([pool.providers.length,pool.counts.providers,pool.counts.total_object_bytes,ledger.count,ledger.excluded_source_ids.length],[192,192,103566304,1125,1125],"genuine current192/current1125 authority");
 eq(adoption.observer_execution,B.prior_native32_observer_execution,"whole prior32 observer execution");
 eq([B.prior_native32_observer_execution.actual_observer_invocations,B.prior_native32_observer_execution.complete_results,B.prior_native32_observer_execution.valid_results],[2,2,1],"prior32 invalid and valid remain distinct");
 const invalid=read("historical_native32_invalid_observation"),valid=read("historical_native32_observation"),zero=read("prior_native33_zero_entry");
 eq([invalid.status,invalid.comparisons,invalid.findings.length,invalid.admitted_source_count,invalid.admitted_candidates],["INVALID_EVIDENCE",874,12,0,[]],"first complete invalid32 result grants no credit");
 eq([valid.status,valid.comparisons,valid.findings,valid.admitted_source_count],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",909,[],3],"prior valid32 result preserved separately");
 eq(zero,B.prior_native33_zero_entry_history.history,"entire33 zero-entry history literal");
 eq([zero.new_adoption_created,zero.execution.source_compiler_invocations,zero.execution.imported_type_invocations,zero.execution.actual_observer_invocations,zero.execution.actual_adopter_invocations],[false,0,0,0,0],"no invented33 consumption observation or adoption");
 eq(zero.failure.consumed_markers,[],"no Native33 consumed identity");
 eq([B.prior_native24_data_adopter_history.actual_adopter_invocations,B.prior_native24_data_adopter_history.complete_adopter_results,B.prior_native24_data_adopter_history.distinct_adopter_results],[2,2,1],"prior24 recovered data history literal");
 eq([B.prior_native25_zero_entry_history.counts.consumed_sources,B.prior_native25_zero_entry_history.new_adoption_created],[0,false],"prior25 zero-entry remains separate");
 const inverse=read("inverse"),bindingInverse=read("bindings_inverse");
 for(const[v,before,after,label]of[[inverse,d.prior_source.raw,d.source.raw,"whole source"],[bindingInverse,d.prior_bindings.raw,d.bindings.raw,"whole binding"]]){
  eq([v.before_utf8,v.after_utf8],[before,after],label+" complete old and new text");eq([H.textPin(v.before_utf8),H.textPin(v.after_utf8)],[v.before,v.after],label+" full hashes");
  let f=v.before_utf8;for(const r of v.ordered_edits){eq(f.slice(r.at_utf16,r.at_utf16+r.before.length),r.before,label+" exact forward extent");f=f.slice(0,r.at_utf16)+r.after+f.slice(r.at_utf16+r.before.length);}
  let b=v.after_utf8;for(const r of [...v.ordered_edits].reverse()){eq(b.slice(r.at_utf16,r.at_utf16+r.after.length),r.after,label+" exact reverse extent");b=b.slice(0,r.at_utf16)+r.before+b.slice(r.at_utf16+r.after.length);}
  eq([f,b],[v.after_utf8,v.before_utf8],label+" complete forward and reverse");
 }
 const regen=Function(d.deriver.raw+";return deriveNative34Adopter;")()(d.prior_source.raw,B);
 eq(regen.source,d.source.raw,"complete deterministic exact source derivation");eq(regen.logical_edits,inverse.logical_edits,"complete logical edit record");
 const extract=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("missing gate "+a);return s.slice(i,j);},a=d.prior_source.raw,b=d.source.raw;
 eq(a.slice(0,a.indexOf("const NATIVE32_ADOPTION_BINDINGS=")),b.slice(0,b.indexOf("const NATIVE34_ADOPTION_BINDINGS=")),"all hash byte and JSON utilities literal");
 for(const[start,end,label]of[
 ["  const candidates=obs.admitted_candidates;","  const totalProviders=","complete source/type/object/axiom candidate gates"],
 ["  const selectedEvidence=targets.map","  const origin=copy","whole selected evidence projection"],
 ["  const members=new Map(),seenReadback=new Set();","  const targets=plan.targets","whole original inventory and member identity gates"]])eq(extract(a,start,end),extract(b,start,end),label+" literal");
 eq(extract(a,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;").replace(/\b189\b/g,"192"),extract(b,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;"),"whole partial partition gate literal except restored provider count");
 eq(extract(a,"  const totalProviders=","  const selectedEvidence=targets.map").replace(/\b189\b/g,"192").replace(/\b1119\b/g,"1125"),extract(b,"  const totalProviders=","  const selectedEvidence=targets.map"),"derived counts and consumed union literal except baseline");
 const stop=b.indexOf("  const members=new Map(),seenReadback=new Set();");
 let prefix=b.slice(0,stop).replace("function buildFinite196Native34Adoption(input){","function preflightNative34AdopterAuthority(input){\n  const checks=[];").replace('const require=(ok,label)=>{if(!ok)throw Error("Native34 adoption input: "+label);};','const require=(ok,label)=>{checks.push({label,matched:!!ok});if(!ok)throw Error("Native34 authority/custody preflight: "+label);};');
 prefix+='  return {schema:"P196_NATIVE34_ADOPTER_AUTHORITY_CUSTODY_PREFLIGHT_V1",status:"STATIC_AUTHORITY_AND_CUSTODY_CHECKED",comparisons:checks.length,findings:[],checks,execution:{actual_adopter_invocations:0,actual_observer_invocations:0,native:0,source:0,original_endpoints:0,refs:0},scope:"Exact source prefix only; stops before partition/admission/provider/output construction."};\n}\n';
 eq(prefix,d.preflight.raw,"pure preflight is exact source prefix and stops before admissions");
 eq([pre.status,pre.comparisons,pre.findings],["STATIC_AUTHORITY_AND_CUSTODY_CHECKED",1059,[]],"whole saved1059 exact prefix checks");
 ok(pre.checks.length===1059&&pre.checks.every(r=>r.matched===true),"all saved prefix checks pass");
 eq(pre.execution,{actual_adopter_invocations:0,actual_observer_invocations:0,native:0,source:0,original_endpoints:0,refs:0},"prefix no actual invocation");
 const body=b.slice(b.indexOf("function buildFinite196Native34Adoption(input){"));
 for(const re of [/\btools\s*\./,/\bfetch\s*\(/,/\bexec\s*\(/,/\bspawn\s*\(/,/\bprocess\s*\./,/\bwriteFile\s*\(/])ok(!re.test(body),"no side-effect capability "+re.source);
 for(const k of [...new Set([...body.matchAll(/\bB\.([A-Za-z0-9_]+)/g)].map(m=>m[1]))])ok(Object.prototype.hasOwnProperty.call(B,k),"direct binding selector exists "+k);
 const embedded=JSON.parse(b.slice(b.indexOf("const NATIVE34_ADOPTION_BINDINGS=")+"const NATIVE34_ADOPTION_BINDINGS=".length,b.indexOf(";\nfunction buildFinite196Native34Adoption")));
 eq(embedded,B,"entire inline immutable binding exact");
 ok(d.observer.raw.includes('const suffix="/native311-runtime-"+run.id+"/lean-4.19.0-linux/bin/lean";'),"current observer literal numeric native311 protocol");
 eq([O.status,O.comparisons,O.findings,O.all_current_members_read,O.current_member_count],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",826,[],true,64],"measured full current observation");
 ok(O.checks.length===826&&O.checks.every(r=>r.pass===true),"all actual826 observation checks pass");
 const refs={},native={};for(const name of ["run","jobs","result","inventory","activation","custody"]){const w=OI.documents[name];eq(H.textPin(w.raw),w.pin,"whole embedded actual "+name);refs[name]=w.pin;native[name]=JSON.parse(w.raw);}
 eq(O.documents,refs,"six exact actual observed documents");eq([O.run_id,O.job_id,O.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"exact current original origin");
 const inv=native.inventory,members=new Map(inv.files.map(r=>[r.path,r.pin]));
 eq([inv.file_count,inv.unique_blob_count,inv.total_bytes,R.files,R.unique_blob_reads,R.total_bytes],[64,56,2739172,64,56,2739172],"actual whole64 members and56 unique bytes");
 eq([R.schema,R.status,R.findings],["P196_NATIVE34_ORIGINAL_MEMBER_WHOLE_BYTE_READBACK_V1","ALL_ORIGINAL_MEMBERS_FULLY_READ_AND_HASH_MATCHED",[]],"literal actual readback schema");
 eq([R.checks.length,new Set(R.checks.map(r=>r.path)).size],[64,64],"exact unique whole readback membership");
 for(const r of R.checks){eq(r.pin,members.get(r.path),"whole current member pin "+r.path);eq(r.whole_member_hash_verified,true,"whole bytes matched "+r.path);}
 const states=O.source_dispositions;
 eq(states.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED"],"complete measured3pass2rejected partition");
 eq(states.filter(r=>r.consumed).length,5,"all five original source entries consumed");
 eq(O.admitted_candidates.map(c=>c.index),[0,1,2],"only complete actual candidates0,1,2");
 const oldIDs=new Set(ledger.excluded_source_ids);
 for(const t of P.targets){ok(!oldIDs.has(t.source.git_blob),"fresh exact source absent1125 "+t.index);eq(states[t.index].source,t.source,"fixed actual source "+t.index);eq(states[t.index].consumed,members.has("source_"+t.index+"/SOURCE_CONSUMED.json"),"exact actual consumption marker "+t.index);}
 for(const c of O.admitted_candidates){
  const t=P.targets[c.index],f="source_"+c.index,tf=f+"_public_types";
  eq([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"whole candidate tuple "+c.index);
  eq(members.get(f+"/SOURCE.lean.txt"),t.source,"actual source bytes "+c.index);eq(members.get(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"actual imported full-type driver "+c.index);
  eq(members.get(c.object_member.path),c.object,"actual source object "+c.index);eq(members.get(c.type_object_member.path),c.type_object_member.pin,"actual type object "+c.index);
  ok(c.object.bytes>0&&c.type_object_member.pin.bytes>0,"positive complete objects "+c.index);
  eq(c.printed_axioms.map(r=>r.declaration),t.audits,"ordered actual axioms "+c.index);
  ok(c.printed_axioms.every(r=>r.axioms.every(ax=>P.allowed_axioms.includes(ax)&&ax!=="sorryAx")),"allowed actual axioms only "+c.index);
 }
 for(const i of [3,4])ok(!inv.files.some(r=>r.path.startsWith("source_"+i+"_public_types/")),"rejected source has no type execution "+i);
 const nb=O.admitted_candidates.reduce((n,c)=>n+c.object.bytes,0);
 eq([O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits,nb],[3,7,7,2124296],"exact candidate object bytes and full type/audit counts");
 eq([pool.providers.length+O.admitted_source_count,ledger.count+states.filter(r=>r.consumed).length,pool.counts.total_object_bytes+nb],[195,1130,105690600],"conditional counts if Root later invokes reviewed adopter");
 return{schema:"P196_NATIVE34_DATA_ADOPTER_STATIC_REVIEW_V1",status:findings.length?"STATIC_FINDINGS":"CLOSED_PREPARATION_STATIC",comparisons:checks.length,findings,checks,retained_authority_custody_preflight:d.preflight_checks.pin,retained_preflight_comparisons:pre.comparisons,actual_input_map:d.input_map.pin,actual_adopter_invocations:0,actual_observer_invocations:0,native_invocations:0,original_endpoint_requests:0,refs:0,conditional_output_counts:{providers:195,current:1130,object_bytes:105690600},qualification:"No adopter invocation or admission output constructed; conditional totals derive from complete saved actual observation."};
}
