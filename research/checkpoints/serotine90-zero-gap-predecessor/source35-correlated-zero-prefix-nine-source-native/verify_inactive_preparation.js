function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


/* P196 recovered-DATA byte integrity utilities.
 * Ordinary known-byte verification only; no provider access or proof acceptance.
 * Standard formats: RFC4648 base64, RFC3629 UTF-8, FIPS180-4 SHA-1/SHA-256.
 * Export: P196RawDataBytes. No atob/btoa/TextEncoder/TextDecoder/crypto.
 */

function verifyNextNineInactivePreparation(E) {
  const checks=[]; const ck=(p,label)=>{if(!p)throw Error(label);checks.push({label,pass:true});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const J=E.inverse,F={},B={};let stages=0;
  for(const [pin,s] of Object.entries(J.source_pool))ck(gitBlob(s)===pin,"full text pool identity "+pin);
  for(const p of J.pairs){
    let s=J.source_pool[p.before_ref];B[p.filename]=s;
    for(const st of p.stages){
      const before=st.before_ref!==undefined?J.source_pool[st.before_ref]:st.before;
      const after=st.after_ref!==undefined?J.source_pool[st.after_ref]:st.after;
      ck(gitBlob(s)===st.before_file && s.slice(st.offset_utf16,st.offset_utf16+before.length)===before,"forward span "+p.filename+" "+stages);
      s=s.slice(0,st.offset_utf16)+after+s.slice(st.offset_utf16+before.length);
      ck(gitBlob(s)===st.after_file,"forward intermediate "+p.filename+" "+stages);stages++;
    }
    ck(s===J.source_pool[p.after_ref],"complete selected body "+p.filename);F[p.filename]=s;
    for(const st of p.stages.slice().reverse()){
      const before=st.before_ref!==undefined?J.source_pool[st.before_ref]:st.before;
      const after=st.after_ref!==undefined?J.source_pool[st.after_ref]:st.after;
      ck(s.slice(st.offset_utf16,st.offset_utf16+after.length)===after,"inverse span "+p.filename);
      s=s.slice(0,st.offset_utf16)+before+s.slice(st.offset_utf16+after.length);
    }
    ck(s===B[p.filename],"complete original body "+p.filename);
  }
  ck(J.files===12 && J.pairs.length===12 && stages===55 && J.stages===55 && J.positions===55,"complete12-file55-position source journal");
  for(const[n,r]of Object.entries(E.selected_records)) ck(gitBlob(F[n])===r.git_blob && utf8(F[n]).length===r.bytes && sha256Text(F[n])===r.sha256,"published selected file "+n);
  const T=JSON.parse(F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const P=JSON.parse(F["future-parent.json"]),M=JSON.parse(F["candidate-inputs.template.json"]);
  ck(gitBlob(F["target_constants.py"])==="3bb430cdb7e663421da741247bdf694b163f7bea" && gitBlob(F["Registry.json"])==="019b1f96b13ce4671b88523ecc26ab6ddb6d2f0a","frozen9 source/registry layer unchanged");
  ck(gitBlob(E.source_layer_index)==="96dd4d6dd3f27048ff8372c115db24f809ce1000" && gitBlob(E.source_layer_checks)==="9fe293b5c880b183aa61bfdf6965f7cb3d902243" && JSON.parse(E.source_layer_checks).checks===457,"prior457 source-layer evidence preserved");
  ck(gitBlob(E.constructor_checks)==="8198c3ab5b5d2880a208e4e167d9cabb49bbc856" && JSON.parse(E.constructor_checks).checks===34,"exact constructor34 evidence preserved");
  ck(Object.keys(M).length===70 && M.base_commit===null && M.restorer_source_git_blob===null && M.current_runtime_authority.ready===false,"incomplete70-field manifest template");
  ck(eq(M.targets,T.APPLICATION_SOURCE_INPUTS) && eq(M.imported_audit_inputs,T.APPLICATION_IMPORTED_AUDIT_INPUTS) && eq(M.audit_public_types,T.APPLICATION_PUBLIC_TYPES) && eq(M.audit_result_types,T.APPLICATION_RESULT_TYPES),"all full source/imported types preserved");
  ck(eq(M.endpoints,T.APPLICATION_AUDITS) && M.expected_new_modules===9 && M.expected_new_builds===9 && M.expected_first_replays===9 && M.expected_full_endpoints===10 && M.expected_explicit_arguments===143,"exact9 builds9 FIRST10 full143 scope");
  ck(M.expected_retained_modules===37 && M.expected_retained_products===259 && M.expected_protected_products===259 && M.expected_installed_files_including_genuine_ledger===260 && M.expected_fresh_products===63 && M.expected_final_products===322,"conditional259→322 product scope");
  ck(M.expected_imported_modules===30 && M.expected_mathematical_source_closure===39 && M.expected_custody_source_graph===46,"mathematical versus custody closure");
  ck(M.retained_accepted_keys===null && M.genuine_parent_ledger===null && M.retained_product_records===null && Object.values(P.parent).every(v=>v===null),"no unobserved product/key/ledger authority");
  ck(M.compiled_cache_admission_allowed===false && M.original_proof_reexecution_allowed===false && M.foundation_key_must_remain_absent===true,"only accepted parent objects with genuine Foundation absence");
  ck(M.current_parent_acquisitions===1 && M.old_original_provider_acquisitions===0 && M.old_parent_reacquisitions===0 && M.historical_semantic_controller_calls===0 && M.separate_capsule_acquisitions===0,"one prospective carrier allocation and no historical execution");
  for(const[n,pin]of Object.entries(M.helper_blobs))ck(F[n]!==undefined && gitBlob(F[n])===pin,"manifest helper pin "+n);
  function keys(raw,prefix){return [...new Set(Array.from(raw.matchAll(new RegExp(prefix+'\\["([^"]+)"\\]',"g")),m=>m[1]))];}
  for(const n of ["preflight.py","run_imported_audits.py"]) for(const key of keys(F[n],"manifest"))ck(Object.prototype.hasOwnProperty.call(M,key),"actual planned manifest key "+n+" "+key);
  const G=F["future_parent_guard.py"];
  for(const m of G.matchAll(/SPEC((?:\["[^"]+"\])+)/g)){let o=P;const path=Array.from(m[1].matchAll(/\["([^"]+)"\]/g),x=>x[1]);for(const k of path){if(o===null)break;ck(o&&typeof o==="object"&&Object.prototype.hasOwnProperty.call(o,k),"actual source specification path "+path.join("."));o=o[k];}}
  for(const key of keys(G,"p"))ck(Object.prototype.hasOwnProperty.call(P.parent,key),"actual parent field "+key);
  for(const m of G.matchAll(/\bt\.([A-Z_][A-Z0-9_]*)/g))ck(Object.prototype.hasOwnProperty.call(T,m[1]),"guard constant interface "+m[1]);
  ck(G.includes('SPEC["status"] == "BOUND_SUCCESSFUL_RECOVERY_PARENT"') && P.status==="INACTIVE_UNBOUND_NO_PARENT_ACCEPTANCE","unbound specification fails before runtime acquisition");
  ck(!G.includes("_LIVE_AUTHORITY") && !/subprocess|urllib|ZipFile|write_bytes/.test(G),"guard/comparison primitives cannot grant admission or execute a process");
  ck(G.includes('ledger == {**baseline, **current_keys}') && G.includes("t.FOUNDATION not in baseline") && G.includes("not set(ledger) & set(t.APPLICATION_MODULES)"),"entire raw ledger continuity and new9 absence");
  ck(G.includes('set(products) == set(t.EXPECTED_PARENT_PRODUCTS)') && G.includes("len(products) == 259") && G.includes("len(keys) == 37"),"actual259 products37 measured keys");
  ck(G.includes('after["all252_product_fingerprints_before"]') && G.includes('full["all259_product_fingerprints_after"]') && G.includes('acceptance["all259_product_fingerprints"]'),"historical252/259 epochs remain distinct");
  const A=F["run_imported_audits.py"];
  ck(A.includes("arguments = [10,9,13,24,13,24,13,11,13,13]") && A.includes("sum(arguments) == 143") && A.includes("len(inputs) == 9"),"complete next9 imported callers");
  ck(A.includes('ALL_TEN_FULL_IMPORTED_EXAMPLES_PASSED') && A.includes('"all322_product_fingerprints_before"') && A.includes('"all322_product_fingerprints_after"') && !A.includes("all259_product_fingerprints"),"final322 imported before/after evidence");
  ck(A.includes("after == before and ledger_after == ledger_before") && A.includes('["lake", "env", "lean", str(local)]'),"no-output full audits preserve every product and ledger byte");
  ck(A.includes('limits["imported_audit_wall_seconds"] == 900') && A.includes('limits["audit_file_wall_seconds"] == 60') && A.includes('os.environ["LEAN_NUM_THREADS"] == "1"'),"unchanged imported resource bounds");
  function functionBody(s,n){const r=new RegExp("^def "+n+"\\(","m"),m=r.exec(s);if(!m)return null;const tail=s.slice(m.index),end=/\n(?=def |save_receipt\(\))/m.exec(tail);return end?tail.slice(0,end.index).trimEnd():tail.trimEnd();}
  for(const n of ["save_receipt","group_exists","stop_group"])ck(functionBody(A,n)===functionBody(B["run_imported_audits.py"],n),"unchanged owned-process/receipt helper "+n);
  const C=F["preflight.py"];
  ck(C.includes('GITHUB_RUN_ATTEMPT"] == "1"') && C.includes('assert len(exact_paths) == 12') && C.includes('assert changed == exact_paths') && C.includes('assert len(fresh_paths) == 10'),"attempt1 exact12-path activation preflight");
  ck(C.includes('ast.parse(raw.decode("utf-8"), filename=name)') && C.includes('t.require_bound_parent_spec()') && C.includes('t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")'),"hosted AST bound-parent and active/inactive source gates preserved");
  ck(C.includes('for pin in t.APPLICATION_OWNER_PINS:') && C.includes('for module in entry["modules"]:') && C.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)'),"all inherited owner sources protected at clean base");
  ck(C.includes('len(manifest["retained_accepted_keys"]) == 37') && C.includes('manifest["expected_protected_products"] == 259') && !C.includes("APPLICATION_COMPILE_CACHE_MODULES"),"successful-parent preflight has no old compiled-only admission");
  ck(F["check.py"].includes('manifest["restorer_source_git_blob"]') && F["check.py"].includes("t.finish_after_and_check()"),"final checker retains exact CORE pin and complete checker entry");
  const src=JSON.parse(E.observed_source_binding),bound=JSON.parse(E.observed_bound_manifest),template=JSON.parse(E.producer_manifest_template);
  ck(gitBlob(E.observed_source_binding)==="d07f4f10340c649792ac2d875d3d30bd535fe1d0" && src.schema==="p196-actual-hosted-source-binding-v1","actual running source binding is not the application manifest");
  ck(gitBlob(E.observed_bound_manifest)===src.bound_manifest && src.bound_manifest==="5c8a2e8d0c535e5add3ab18f4f17b2402ba28d16","actual78-field bound application manifest");
  const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
  ck(Object.keys(bound).length===78 && eq(stable(bound),stable({...template,base_commit:src.base_commit})),"actual producer template differs only by observed base");
  ck(src.observed_status==="in_progress" && src.observed_conclusion===null && E.parent_acceptance_observed===false,"running source observation is not native acceptance");
  ck(J.active_workflow===null && J.full_admission===null && J.current_parent_acceptance===null && E.operations.python===0 && E.operations.native===0 && E.operations.providers===0 && E.operations.refs===0,"inactive incomplete source boundary");
  return {schema:"p196-next9-inactive-preparation-source-checks-v1",status:"PASS_INCOMPLETE_SOURCE_TEMPLATE_ONLY",checks:checks.length,failures:0,files:12,stages:55,positions:55,ready:false,parent_acceptance_claimed:false,results:checks};
}
