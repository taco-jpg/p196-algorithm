function validateExistingPoolRepair1Decoder(s,ops,H) {
 const checks=[];const need=(value,name)=>checks.push({name,pass:!!value});
 const parent=s.raw.decoder,decoder=s.decoder,producer=ops.F["print_retained_diagnostics.py"],peer=s.parentReview;
 function inverse(record,before,after){let out=before;for(const x of record.operations){need(out.split(x.before).length-1===x.replacements,"forward count "+record.path+" "+x.label);out=out.split(x.before).join(x.after);}need(out===after,"exact forward "+record.path);let back=after;for(const x of [...record.operations].reverse()){for(const pos of x.offsets_before){need(back.slice(pos,pos+x.after.length)===x.after,"inverse span "+record.path+" "+x.label+" "+pos);back=back.slice(0,pos)+x.before+back.slice(pos+x.after.length);}}need(back===before,"exact inverse "+record.path);}
 inverse(s.derivation,parent,decoder);inverse(s.producerDerivation,s.raw["reference/print_retained_diagnostics.py"],producer);
 const spans=[
 ["sha256Bytes","function sha256Bytes(input) {","\nfunction decode"],
 ["encode","  function encode(bytes) {","\n  function decode(value)"],
 ["decode","  function decode(value) {","\n  const ROOT="],
 ["sameObject","  function sameObject(a,b) {","\n  function header"],
 ["header","  function header(v) {","\n  const files="]
 ];
 const helpers=[];
 for(const[name,start,end]of spans){function section(raw){const a=raw.indexOf(start),b=raw.indexOf(end,a);need(a>=0&&b>a,"helper span "+name);return raw.slice(a,b+1);}const a=section(parent),b=section(decoder),pin=peer.unchanged_helpers.find(x=>x.name===name);need(a===b,"helper unchanged "+name);const d=H.describe(b);need(pin&&d.sha256===pin.sha256&&d.bytes===pin.bytes,"helper accepted identity "+name);helpers.push({name,...d});}
 const roots={ROOT:"/workspace/scratch/41adaf5a294f",D:"/workspace/scratch/41adaf5a294f/"+ops.D,STATE:"/workspace/scratch/41adaf5a294f/"+ops.D+"/hosted_first_compile",STAGING:ops.STAGING+"/ProfileExistingPoolKeyBridge/attempt_0001",ATTEMPT:"/workspace/scratch/41adaf5a294f/"+ops.D+"/compile_history/ProfileExistingPoolKeyBridge/attempt_0001",PACKAGE:"/home/runner/work/p196-algorithm/p196-algorithm/"+ops.P};
 need(decoder.includes("const D=ROOT+'/"+ops.D+"';"),"exact D declaration");
 need(decoder.includes("const STAGING='"+roots.STAGING+"';"),"exact staging declaration");
 need(decoder.includes("const ATTEMPT=D+'/compile_history/ProfileExistingPoolKeyBridge/attempt_0001';"),"exact attempt declaration");
 need(decoder.includes("const PACKAGE='"+roots.PACKAGE+"';"),"exact package declaration");
 const start=decoder.indexOf("  const selections=["),end=decoder.indexOf("\n  ];",start);
 need(start>=0&&end>start,"fixed decoder selection span");
 const selected=[...decoder.slice(start,end).matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:roots[m[2]]+m[3]}));
 need(selected.length===23&&new Set(selected.map(x=>x.role)).size===23,"exact 23 unique roles");
 need(JSON.stringify(selected)===JSON.stringify(s.contract.fixed_roles),"all contract roles and paths exact");
 const proot={package:roots.PACKAGE,ROOT:roots.ROOT,D:roots.D,STATE:roots.STATE,STAGING:roots.STAGING,ATTEMPT:roots.ATTEMPT};
 const picks=[...producer.matchAll(/\('([^']+)', (package|ROOT|D|STATE|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)].map(m=>({role:m[1],path:proot[m[2]]+"/"+m[3]}));
 need(picks.length===23,"actual producer role count");
 for(let i=0;i<23;i++)need(JSON.stringify(selected[i])===JSON.stringify(picks[i]),"producer decoder role path "+i);
 need(decoder.includes("v.files_planned===23&&v.maximum_file_bytes===2097152&&v.maximum_total_bytes===8388608&&v.chunk_bytes===3072"),"exact decoder caps");
 need(producer.includes("MAX_FILE_BYTES = 2 * 1024 * 1024")&&producer.includes("MAX_TOTAL_BYTES = 8 * 1024 * 1024")&&producer.includes("CHUNK_BYTES = 3072"),"exact producer caps");
 need(decoder.includes("v.schema==='"+ops.plan.stdout_diagnostic.schema+"'"),"exact producer frame schema");
 need(decoder.includes("schema:'p196-profile-existing-pool-key-bridge-repair1-owned-original-stage-stdout-decoding-v1'"),"exact decoder result schema");
 need(decoder.includes("/^(?:\\uFEFF)?\\d{4}-\\d\\d-\\d\\dT[^\\s]+\\s+$/"),"single BOM timestamp prefix preserved");
 need(!decoder.includes("FactoredNumericCorrespondence")&&!decoder.includes("profile_factored_numeric_correspondence")&&!decoder.includes("profile-factored-numeric-correspondence"),"no stale parent literal");
 need(H.sha256(decoder)===s.contract.decoder_sha256&&H.gitBlob(decoder)===s.contract.decoder_git_blob,"contract decoder identity");
 need(H.sha256(producer)===s.contract.producer_sha256&&H.gitBlob(producer)===s.contract.producer_git_blob&&H.bytes(producer)===s.contract.producer_bytes,"contract producer identity");
 need(s.contract.hosted_source_commit===ops.publication.commit&&s.contract.hosted_prefix===ops.P,"frozen operations binding");
 need(s.contract.plan_sha256===ops.A["plan.json"].sha256&&s.contract.source_manifest_sha256===ops.A["source_manifest.json"].sha256,"actual source plan manifest pins");
 for(const[key,value]of Object.entries(s.contract))if(key.startsWith("actual_")&&key!=="actual_binding_and_independent_review_required_before_decode")need(value===null,"future execution null "+key);
 need(s.contract.actual_binding_and_independent_review_required_before_decode===true,"independent actual binding gate");
 need(s.contract.original_intake_owner==="Root"&&s.contract.prior_original_first_compile_intake_closed===true,"sole original intake ownership and history");
 need(s.contract.new_target_compile_ordinal===2&&s.contract.changed_source_compile_ordinal===1,"fresh changed-source ordinals");
 for(const key of ["decoder_invocations","original_log_reads","artifact_downloads","archive_scans","proof_calls"])need(s.contract[key]===0,"zero source preparation "+key);
 for(const[path,raw]of Object.entries(s.F)){const d=H.describe(raw);need(d.git_blob===s.A[path].git_blob&&d.sha256===s.A[path].sha256&&d.bytes===s.A[path].bytes,"exact retained file "+path);}
 need(H.sha256(s.parentReviewRaw)==="ba2bd89b3452c1ae250b651e6cd241b5ed8d48abd51ddc1522d9879bb5ee7d05","accepted parent peer bytes");
 return {schema:"p196-existing-pool-congruence-repair1-decoder-source-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,unchanged_helpers:helpers,roles:selected,decoder_invocations:0,fixture_invocations:0,subject_evaluations:0,original_log_reads:0,artifact_downloads:0,archive_scans:0,proof_calls:0};
}
