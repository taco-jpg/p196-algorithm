// Read-only source-text comparison. No Python controller, original artifact, Lean, or provider log is executed or read.
const REPAIR196_PINS = {
  "wrapper": "c9969e3912da3272b55074d08092ae4bfa7b3d76",
  "constants": "de8cac7d236360ac588ed4a433735ccb1f21ad20",
  "legacy": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
  "admission": "41abf702088991b589464ce82e07d11343171f6d",
  "actual1359": "d42e22c4810cc75ebe89d204e182019a331dafa9",
  "baseline_manifest": "2bdd5bd896aa9b5ae284da9264cbfbb901d95af7",
  "failed_bound_manifest": "9fe491e27f7a064ea4a8a8db827f0f15ec3e0706",
  "corrected_manifest": "ea12b3df0f703e347ab0d01fddb9c44fc9d0f5e9"
};
const repair196Hashes = (function(){function utf8Bytes(text) {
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
;function sha1Bytes(input) {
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
};return{utf8Bytes,sha256Text,gitBlobText};})();

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function expectedFromSourceText(files,baseCommit,restorerBlob){
 const read=(file,name)=>literalAssignment(files[file],name);
 const getAll=(file,names)=>Object.fromEntries(names.map(name=>[name,read(file,name)]));
 const l=getAll("legacy",["APPLICATION_ACCEPTED_MODULES","APPLICATION_ACCEPTED_KEYS","APPLICATION_MODULE_DONORS","APPLICATION_ACCEPTANCE_AUTHORITIES","APPLICATION_OWNER_PINS","APPLICATION_OWNER_DONORS","APPLICATION_SUPPORT_FILES","APPLICATION_KNOWN_ABSENT_KEYS","APPLICATION_PROVENANCE_ONLY_MODULES","APPLICATION_AUTHORITY_HELPERS","PRODUCER_TAGS","PRODUCERS","CENTRALONE_PRODUCER"]);
 if(!files.legacy.includes('PRODUCERS["centralone"] = CENTRALONE_PRODUCER'))throw Error("Central-one assignment absent");
 l.PRODUCERS.centralone=l.CENTRALONE_PRODUCER;
 const a=getAll("admission",["ADDITIONAL_MODULES","ADDITIONAL_KEYS","ADDITIONAL_AUTHORITY_PATHS","ADDITIONAL_OWNER_PINS","ACTUAL1359_PRODUCER"]);
 const t=getAll("constants",["APPLICATION_PACKET","APPLICATION_RUNTIME","APPLICATION_PROJECT","APPLICATION_WORKFLOW","APPLICATION_SUCCESS","APPLICATION_MODULES","APPLICATION_BLOBS","APPLICATION_IMPORTS","APPLICATION_ENDPOINTS","APPLICATION_AUDITS","APPLICATION_SOURCE_AUDITS","APPLICATION_STANDARD_IMPORTS","APPLICATION_FRESH_DEPENDENCIES","APPLICATION_PUBLIC_TYPES","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_RESULT_TYPES","APPLICATION_IMPORTED_MODULES","APPLICATION_IMPORTED_KEYS","APPLICATION_IMPORTED_AUDIT_INPUTS"]);
 const accepted=[...l.APPLICATION_ACCEPTED_MODULES,...a.ADDITIONAL_MODULES];
 const retained=accepted.filter(m=>!t.APPLICATION_IMPORTED_MODULES.includes(m));
 const generic=read("actual1359","GENERIC1359_PRODUCER");
 const provenance=[...new Set([...l.APPLICATION_PROVENANCE_ONLY_MODULES.filter(m=>!t.APPLICATION_IMPORTED_MODULES.includes(m)),...retained,...a.ACTUAL1359_PRODUCER.modules.filter(m=>!accepted.includes(m)),...generic.modules.filter(m=>!accepted.includes(m))])];
 const ownerPins={...l.APPLICATION_OWNER_PINS,...a.ADDITIONAL_OWNER_PINS};
 const helpers={...l.APPLICATION_AUTHORITY_HELPERS};
 for(const[label,[filename,blob]]of Object.entries(read("wrapper","_LOCAL_HELPERS")))helpers[label]={path:t.APPLICATION_PACKET+"/"+filename,git_blob:blob};
 const spec=a.ACTUAL1359_PRODUCER;
 const additionalMeta={...spec.metadata,source_git_blobs:{...spec.blobs},accepted_replay_keys:{...spec.keys},expected_fresh_modules:2,expected_fresh_replays:2,expected_audited_endpoints:5,raw_receipt_pins:{...spec.raw_receipt_pins}};
 return{
  base_commit:baseCommit,
  targets:t.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:t.APPLICATION_BLOBS[m],source_checkpoint_path:t.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",imports:t.APPLICATION_IMPORTS[m],endpoints:t.APPLICATION_ENDPOINTS[m]})),
  registry_path:"lean/registry.d/"+t.APPLICATION_PROJECT+".json",registry_key:t.APPLICATION_PROJECT,workflow_path:t.APPLICATION_WORKFLOW,
  endpoints:t.APPLICATION_AUDITS,imported_audit_inputs:t.APPLICATION_IMPORTED_AUDIT_INPUTS,
  audit_explicit_argument_counts:t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:t.APPLICATION_PUBLIC_TYPES,audit_result_types:t.APPLICATION_RESULT_TYPES,source_audit_declarations:t.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:t.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:t.APPLICATION_FRESH_DEPENDENCIES,
  expected_fresh_modules:3,expected_fresh_replays:3,expected_audited_endpoints:3,expected_imported_project_modules:1,expected_restored_project_modules:38,expected_original_product_count:266,expected_installed_file_count:267,
  accepted_dependencies:{...l.APPLICATION_ACCEPTED_KEYS,...a.ADDITIONAL_KEYS},imported_dependencies:t.APPLICATION_IMPORTED_KEYS,
  dependency_donors:{...l.APPLICATION_MODULE_DONORS,...Object.fromEntries(a.ADDITIONAL_MODULES.map(m=>[m,"actual1359"]))},
  retained_not_imported_modules:retained,
  acceptance_authorities:{...l.APPLICATION_ACCEPTANCE_AUTHORITIES,...Object.fromEntries(Object.entries(a.ADDITIONAL_AUTHORITY_PATHS).map(([m,path])=>[m,{donor:"actual1359",path}]))},
  ownership_files:Object.keys(ownerPins),ownership_file_blobs:ownerPins,
  ownership_file_donors:{...l.APPLICATION_OWNER_DONORS,...Object.fromEntries(Object.keys(a.ADDITIONAL_OWNER_PINS).map(name=>[name,"actual1359"]))},
  support_file_blobs:l.APPLICATION_SUPPORT_FILES,
  authority_helper_blobs:Object.fromEntries(Object.values(helpers).map(row=>[row.path,row.git_blob])),
  donors:[...l.PRODUCER_TAGS.map(tag=>l.PRODUCERS[tag].metadata),additionalMeta],
  live_ledger_donor:"centralone",known_absent_accepted_ledger_keys:l.APPLICATION_KNOWN_ABSENT_KEYS,additional_ledger_membership:"OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
  provenance_only_modules:provenance,
  resource_limits:{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1},
  restorer_source_git_blob:restorerBlob
 };
}
function normalizedJSON(x){
 if(Array.isArray(x))return x.map(normalizedJSON);
 if(x!==null&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalizedJSON(x[k])]));
 return x;
}
function equalJSON(a,b){return JSON.stringify(normalizedJSON(a))===JSON.stringify(normalizedJSON(b));}


function verifyRepair196(files,stages){
 const checks=[],ok=(id,pass,detail)=>{checks.push({id,pass,detail});if(!pass)throw Error(id);};
 for(const[k,pin]of Object.entries(REPAIR196_PINS))ok("exact_input_"+k,repair196Hashes.gitBlobText(files[k],repair196Hashes.utf8Bytes)===pin,pin);
 const old=JSON.parse(files.baseline_manifest),bound=JSON.parse(files.failed_bound_manifest),next=JSON.parse(files.corrected_manifest);
 const expected=expectedFromSourceText(files,null,REPAIR196_PINS.wrapper);
 const boundExpected=expectedFromSourceText(files,bound.base_commit,REPAIR196_PINS.wrapper);
 const keys=[...new Set([...Object.keys(bound),...Object.keys(boundExpected)])];
 const fields=keys.map(field=>({field,original_matches_expected:equalJSON(bound[field],boundExpected[field]),corrected_matches_expected:equalJSON(next[field],expected[field])}));
 const mismatches=fields.filter(x=>!x.original_matches_expected).map(x=>x.field);
 ok("all_actual_manifest_fields_compared",keys.length===37&&Object.keys(old).length===37&&Object.keys(next).length===37,keys);
 ok("only_two_original_field_mismatches",equalJSON(mismatches,["retained_not_imported_modules","provenance_only_modules"]),mismatches);
 ok("full_corrected_expected_manifest",equalJSON(next,expected),fields);
 ok("bound_original_only_base_changed",equalJSON({...bound,base_commit:null},old)&&bound.base_commit==="5be54324a3f2cb0be6df0790132a5aa46b14a771",bound.base_commit);
 ok("corrected_base_unbound",next.base_commit===null,null);
 const changed=Object.keys(old).filter(k=>!equalJSON(old[k],next[k]));
 ok("only_two_corrected_fields",equalJSON(changed,mismatches),changed);
 for(const field of mismatches)ok("same_members_"+field,old[field].length===next[field].length&&equalJSON([...old[field]].sort(),[...next[field]].sort()),{length:next[field].length,changed_positions:old[field].map((v,i)=>v!==next[field][i]?i:null).filter(x=>x!==null)});
 ok("ordered_owners_unchanged",equalJSON(old.ownership_files,next.ownership_files)&&next.ownership_files.length===23,next.ownership_files);
 let forward=files.baseline_manifest;
 for(const stage of stages){ok("forward_stage_"+stage.stage,forward.slice(stage.character_offset,stage.character_offset+stage.before.length)===stage.before,stage.field);forward=forward.slice(0,stage.character_offset)+stage.after+forward.slice(stage.character_offset+stage.before.length);ok("forward_stage_identity_"+stage.stage,repair196Hashes.gitBlobText(forward,repair196Hashes.utf8Bytes)===stage.after_git_blob,stage.after_git_blob);}
 ok("full_forward_exact",forward===files.corrected_manifest,REPAIR196_PINS.corrected_manifest);
 let reverse=files.corrected_manifest;
 for(const stage of [...stages].reverse()){ok("inverse_stage_"+stage.stage,reverse.slice(stage.character_offset,stage.character_offset+stage.after.length)===stage.after,stage.field);reverse=reverse.slice(0,stage.character_offset)+stage.before+reverse.slice(stage.character_offset+stage.after.length);ok("inverse_stage_identity_"+stage.stage,repair196Hashes.gitBlobText(reverse,repair196Hashes.utf8Bytes)===stage.before_git_blob,stage.before_git_blob);}
 ok("full_inverse_exact",reverse===files.baseline_manifest,REPAIR196_PINS.baseline_manifest);
 ok("all_accepted_keys_exact",equalJSON(old.accepted_dependencies,next.accepted_dependencies)&&Object.keys(next.accepted_dependencies).length===38,Object.keys(next.accepted_dependencies).length);
 ok("all_donor_authority_exact",equalJSON(old.donors,next.donors)&&equalJSON(old.acceptance_authorities,next.acceptance_authorities)&&equalJSON(old.dependency_donors,next.dependency_donors),next.donors.map(d=>({tag:d.tag,run_id:d.run_id,id:d.id})));
 ok("all_helper_bindings_exact",equalJSON(old.authority_helper_blobs,next.authority_helper_blobs)&&Object.keys(next.authority_helper_blobs).length===9,next.authority_helper_blobs);
 ok("all_three_source_types_audits_exact",["targets","endpoints","imported_audit_inputs","audit_public_types","audit_result_types","audit_explicit_argument_counts","source_audit_declarations"].every(k=>equalJSON(old[k],next[k])),next.targets.map(t=>({module:t.module,source_git_blob:t.source_git_blob})));
 ok("exact_three_scope",next.expected_fresh_modules===3&&next.expected_fresh_replays===3&&next.expected_audited_endpoints===3&&equalJSON(Object.values(next.audit_explicit_argument_counts),[0,0,0]),[3,3,3]);
 ok("exact_restoration_scope",next.expected_imported_project_modules===1&&next.expected_restored_project_modules===38&&next.expected_original_product_count===266&&next.expected_installed_file_count===267&&next.retained_not_imported_modules.length===37&&next.provenance_only_modules.length===47,{imports:1,restored:38,products:266,files:267,owners:23,retained_not_imported:37,provenance_only:47});
 ok("resources_and_live_ledger_unchanged",equalJSON(old.resource_limits,next.resource_limits)&&old.live_ledger_donor===next.live_ledger_donor&&equalJSON(old.known_absent_accepted_ledger_keys,next.known_absent_accepted_ledger_keys),next.resource_limits);
 ok("bytes_length_preserved",repair196Hashes.utf8Bytes(files.baseline_manifest).length===repair196Hashes.utf8Bytes(files.corrected_manifest).length,repair196Hashes.utf8Bytes(files.corrected_manifest).length);
 return{schema:"p196-gate196-manifest-source-comparison-v1",status:"PASS",check_count:checks.length,checks,all_manifest_fields:fields,original_mismatch_fields:mismatches,whole_forward_inverse:true,controller_executions:0,original_provider_log_reads:0,binary_payload_reads:0,native_executions:0,ref_changes:0};
}
