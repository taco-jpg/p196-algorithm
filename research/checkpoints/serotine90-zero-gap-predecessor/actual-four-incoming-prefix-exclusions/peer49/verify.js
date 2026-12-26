"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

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

function verifyNineGateIndependent(a, extra) {
 const checks=[], detail={};
 const check=(name,ok,evidence={})=>{if(!ok)throw Error(name+": "+JSON.stringify(evidence));checks.push({name,status:"PASS",...evidence});};
 const same=(x,y)=>{if(x===y)return true;if(!x||!y||typeof x!=="object"||typeof y!=="object")return false;if(Array.isArray(x)||Array.isArray(y))return Array.isArray(x)&&Array.isArray(y)&&x.length===y.length&&x.every((z,i)=>same(z,y[i]));const p=Object.keys(x).sort(),q=Object.keys(y).sort();return same(p,q)&&p.every(k=>same(x[k],y[k]));};
 const count=(s,t)=>s.split(t).length-1;
 const uniq=a=>[...new Set(a)];
 const take=(s,keys)=>Object.fromEntries(keys.map(k=>[k,literalAssignment(s,k)]));
 const pin={"core":"e9326de5700ff96edd549802c4c774ab4629ae6f","manifest":"377d2c1c6f3a694e17203874ad45332d94a78497","constants":"50ec297acf6046b588fd60741b2469fd257781cd","registry":"c1dd271131cd78048846d9050d013e141209d6d1","preflight":"3449029c44235dd31bce7bd5a2df002ab9688739","checker":"5d5d5fdf9287140de95de3f97259d551453b5ceb","collector":"3cc2e5b8ed36f4c73f43c9b1e7e0b5c6a371f8de","imported_runner":"5b59ead48cddd445bb50a5d5c42e869a287dc7a4","workflow":"2063269d784734d34ee91fd7eaec445ddd9b7d09"};
 const f=Object.fromEntries(Object.entries(a.files).map(([k,v])=>[k,v.text]));
 check("nine frozen whole-file Git identities",Object.entries(pin).every(([k,p])=>a.files[k].pin===p&&git(f[k])===p),{pins:pin});
 check("literal hash vectors",git("hello\n")==="ce013625030ba8dba906f756967f9e9ca394464a"&&sha256Text("abc")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 const ckeys=Object.keys(a.constants), n=take(f.constants,ckeys);
 check("constants parsed directly from Python literals",same(n,a.constants));
 check("current manifest is exact parsed bytes",same(JSON.parse(f.manifest),a.manifest));
 check("supplemental immutable original source identities",git(extra.oldTargetConstants)==="7a12bbb62140d84b86b1e85231fe5fbc5e9c8e8a"&&git(extra.oldActualAuthority)==="d42e22c4810cc75ebe89d204e182019a331dafa9");
 check("four immutable historical authorities",git(a.parent_helper)==="a98c4482e1e198ae16debbeccdb4aefd1d226fc7"&&git(a.old_wrapper)==="6ddc03aa51c748ae7499374e3d367738414245b9"&&git(a.legacy_authority)==="a4ba5e14a2b01ba2912f7850bd3df2de289f53a1"&&git(a.extra_admission)==="41abf702088991b589464ce82e07d11343171f6d");
 const inverseRecords=[];
 function verifyDelta(original) {
  const z={...original,stages:original.stages.map(h=>({...h,label:h.label??h.name,old:h.old??h.before,new:h.new??h.after}))};
  const before=z.before??z.before_source,after=z.after??z.after_source;
  check("delta endpoints "+(z.name??z.path??z.label??z.before_git_blob),git(before)===z.before_git_blob&&git(after)===z.after_git_blob);
  let s=before,occ=0;
  const rows=[];
  for(const h of z.stages){
   if(git(s)!==h.before_git_blob)throw Error("stage before "+h.label);
   if(!Array.isArray(h.positions)||h.positions.some((p,i)=>!Number.isInteger(p)||p<0||(i&&p<=h.positions[i-1])||s.slice(p,p+h.old.length)!==h.old))throw Error("positions "+h.label);
   const out=h.positions.reduceRight((t,p)=>t.slice(0,p)+h.new+t.slice(p+h.old.length),s);
   if(git(out)!==h.after_git_blob)throw Error("stage after "+h.label);
   const ps=h.positions.map((p,i)=>p+i*(h.new.length-h.old.length));
   const back=ps.reduceRight((t,p)=>{if(t.slice(p,p+h.new.length)!==h.new)throw Error("reverse slice "+h.label);return t.slice(0,p)+h.old+t.slice(p+h.new.length);},out);
   if(back!==s)throw Error("stage reverse "+h.label);
   s=out;occ+=h.positions.length;rows.push({label:h.label,positions:h.positions,before:h.before_git_blob,after:h.after_git_blob});
  }
  if(s!==after)throw Error("whole forward");
  for(const h of [...z.stages].reverse()){
   const ps=h.positions.map((p,i)=>p+i*(h.new.length-h.old.length));
   s=ps.reduceRight((t,p)=>t.slice(0,p)+h.old+t.slice(p+h.new.length),s);
  }
  if(s!==before)throw Error("whole reverse");
  const result={name:z.name??z.path??z.label??z.before_git_blob,before:z.before_git_blob,after:z.after_git_blob,stages:z.stages.length,occurrences:occ,forward_exact:true,reverse_exact:true,stage_records:rows};
  inverseRecords.push(result);return result;
 }
 const fileDeltas=[...a.inverse.files,...a.cg_inverse.files];
 const ds=fileDeltas.map(verifyDelta);
 check("all nine complete forward and reverse files",ds.length===9&&ds.every(z=>Object.values(pin).includes(z.after)),{stages:ds.reduce((s,z)=>s+z.stages,0),occurrences:ds.reduce((s,z)=>s+z.occurrences,0)});
 check("exact150 file stages and177 literal positions",ds.reduce((s,z)=>s+z.stages,0)===150&&ds.reduce((s,z)=>s+z.occurrences,0)===177);
 const pd=Object.values(a.inverse.parent_derivations).map(verifyDelta);
 check("exact15 historical component stages and17 positions",pd.reduce((s,z)=>s+z.stages,0)===15&&pd.reduce((s,z)=>s+z.occurrences,0)===17);
 const q=a.inverse.parent_derivations, rd=q.recoveredParentReadDerivation, cd=q.recoveredParentCheckDerivation, nd=q.recoveredParentNestedDerivation;
 check("historical validator components match real immutable sources",a.parent_helper.includes(rd.before)&&a.parent_helper.includes(cd.before)&&cd.after===nd.before&&f.core.includes(rd.after)&&f.core.includes(nd.after));
 const legacyKeys=["APPLICATION_ACCEPTED_MODULES","APPLICATION_ACCEPTED_KEYS","APPLICATION_ACCEPTED_SOURCE_BLOBS","APPLICATION_ACCEPTED_IMPORTS","APPLICATION_ACCEPTANCE_AUTHORITIES","APPLICATION_OWNER_PINS","APPLICATION_SUPPORT_FILES","APPLICATION_KNOWN_ABSENT_KEYS","APPLICATION_PROVENANCE_ONLY_MODULES","APPLICATION_AUTHORITY_HELPERS"];
 const l=take(a.legacy_authority,legacyKeys);
 const e=take(a.extra_admission,["ACTUAL1359_PRODUCER","ADDITIONAL_MODULES","ADDITIONAL_KEYS","ADDITIONAL_SOURCE_BLOBS","ADDITIONAL_IMPORTS","ADDITIONAL_AUTHORITY_PATHS","ADDITIONAL_OWNER_PINS"]);
 const g=literalAssignment(extra.oldActualAuthority,"GENERIC1359_PRODUCER");
 const old=take(extra.oldTargetConstants,ckeys);
 old.APPLICATION_ACCEPTED_MODULES=[...l.APPLICATION_ACCEPTED_MODULES,...e.ADDITIONAL_MODULES];
 old.APPLICATION_ACCEPTED_KEYS={...l.APPLICATION_ACCEPTED_KEYS,...e.ADDITIONAL_KEYS};
 old.APPLICATION_ACCEPTED_SOURCE_BLOBS={...l.APPLICATION_ACCEPTED_SOURCE_BLOBS,...e.ADDITIONAL_SOURCE_BLOBS};
 old.APPLICATION_ACCEPTED_IMPORTS={...l.APPLICATION_ACCEPTED_IMPORTS,...e.ADDITIONAL_IMPORTS};
 old.APPLICATION_OWNER_PINS={...l.APPLICATION_OWNER_PINS,...e.ADDITIONAL_OWNER_PINS};
 old.APPLICATION_ACCEPTANCE_AUTHORITIES={...l.APPLICATION_ACCEPTANCE_AUTHORITIES,...Object.fromEntries(Object.entries(e.ADDITIONAL_AUTHORITY_PATHS).map(([m,path])=>[m,{donor:"actual1359",path}]))};
 old.APPLICATION_SUPPORT_FILES=l.APPLICATION_SUPPORT_FILES;
 old.APPLICATION_KNOWN_ABSENT_KEYS=l.APPLICATION_KNOWN_ABSENT_KEYS;
 old.APPLICATION_RETAINED_NOT_IMPORTED_MODULES=old.APPLICATION_ACCEPTED_MODULES.filter(m=>!old.APPLICATION_IMPORTED_MODULES.includes(m));
 old.APPLICATION_PROVENANCE_ONLY_MODULES=uniq([...l.APPLICATION_PROVENANCE_ONLY_MODULES.filter(m=>!old.APPLICATION_IMPORTED_MODULES.includes(m)),...old.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,...e.ACTUAL1359_PRODUCER.modules.filter(m=>!old.APPLICATION_ACCEPTED_MODULES.includes(m)),...g.modules.filter(m=>!old.APPLICATION_ACCEPTED_MODULES.includes(m))]);
 old.APPLICATION_AUTHORITY_HELPERS={...l.APPLICATION_AUTHORITY_HELPERS,...Object.fromEntries(Object.entries(literalAssignment(a.old_wrapper,"_LOCAL_HELPERS")).map(([k,[filename,blob]])=>[k,{path:old.APPLICATION_PACKET+"/"+filename,git_blob:blob}]))};
 check("original38-source custody reconstructed from34plus4",l.APPLICATION_ACCEPTED_MODULES.length===34&&e.ADDITIONAL_MODULES.length===4&&old.APPLICATION_ACCEPTED_MODULES.length===38&&Object.keys(old.APPLICATION_OWNER_PINS).length===23);
 const p=literalAssignment(f.core,"CONTINUATION_PRODUCER"), spec=literalAssignment(a.parent_helper,"SPEC");
 check("producer literal equals saved actual original208",same(p,a.provider)&&p.source_commit===a.provider_evidence.source_commit&&p.run_id===a.provider_evidence.run_id&&p.job_id===a.provider_evidence.job_id&&p.run_attempt===1);
 const d={...n};
 d.APPLICATION_ACCEPTED_MODULES=[...old.APPLICATION_ACCEPTED_MODULES,...old.APPLICATION_MODULES];
 d.APPLICATION_ACCEPTED_KEYS={...old.APPLICATION_ACCEPTED_KEYS,...p.original_first_replay_keys};
 d.APPLICATION_ACCEPTED_SOURCE_BLOBS={...old.APPLICATION_ACCEPTED_SOURCE_BLOBS,...old.APPLICATION_BLOBS};
 d.APPLICATION_ACCEPTED_IMPORTS={...old.APPLICATION_ACCEPTED_IMPORTS,...old.APPLICATION_IMPORTS};
 d.APPLICATION_IMPORTED_KEYS=Object.fromEntries(n.APPLICATION_IMPORTED_MODULES.map(m=>[m,d.APPLICATION_ACCEPTED_KEYS[m]]));
 d.APPLICATION_MODULE_DONORS=Object.fromEntries(d.APPLICATION_ACCEPTED_MODULES.map(m=>[m,"continuation202"]));
 d.APPLICATION_RETAINED_NOT_IMPORTED_MODULES=d.APPLICATION_ACCEPTED_MODULES.filter(m=>!n.APPLICATION_IMPORTED_MODULES.includes(m));
 d.APPLICATION_OWNER_PINS={...old.APPLICATION_OWNER_PINS,["lean/registry.d/"+old.APPLICATION_PROJECT+".json"]:"70433433d7f306f38dd5ef7f7725d09cbdb7dee2"};
 d.APPLICATION_OWNER_DONORS=Object.fromEntries(Object.keys(d.APPLICATION_OWNER_PINS).map(k=>[k,"continuation202"]));
 d.APPLICATION_SUPPORT_FILES=old.APPLICATION_SUPPORT_FILES;
 d.APPLICATION_KNOWN_ABSENT_KEYS=old.APPLICATION_KNOWN_ABSENT_KEYS;
 d.APPLICATION_PROVENANCE_ONLY_MODULES=uniq([...old.APPLICATION_PROVENANCE_ONLY_MODULES.filter(m=>!n.APPLICATION_IMPORTED_MODULES.includes(m)),...d.APPLICATION_RETAINED_NOT_IMPORTED_MODULES]);
 const pp=literalAssignment(f.core,"PARENT_PACKET");
 d.APPLICATION_AUTHORITY_HELPERS={...old.APPLICATION_AUTHORITY_HELPERS,original_seven_target_wrapper:{path:pp+"/restore_inputs.py",git_blob:"6ddc03aa51c748ae7499374e3d367738414245b9"},completed_original202_continuation:{path:pp+"/continue_original202.py",git_blob:literalAssignment(f.core,"PARENT_HELPER_BLOB")},current_target_constants:{path:n.APPLICATION_PACKET+"/target_constants.py",git_blob:literalAssignment(f.core,"TARGET_CONSTANTS_BLOB")}};
 d.APPLICATION_ACCEPTANCE_AUTHORITIES=Object.fromEntries(d.APPLICATION_ACCEPTED_MODULES.map(m=>{let rel;if(old.APPLICATION_ACCEPTED_MODULES.includes(m)){const x=old.APPLICATION_ACCEPTANCE_AUTHORITIES[m];rel=spec.view_prefixes[x.donor]+x.path;}else rel=spec.original_report;return[m,{donor:"continuation202",path:p.original202_view+rel}];}));
 check("actual45-source and24-owner custody",d.APPLICATION_ACCEPTED_MODULES.length===45&&Object.keys(d.APPLICATION_ACCEPTED_KEYS).length===45&&Object.keys(d.APPLICATION_OWNER_PINS).length===24&&Object.keys(d.APPLICATION_AUTHORITY_HELPERS).length===12);
 const em={base_commit:null,targets:n.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:n.APPLICATION_BLOBS[m],source_checkpoint_path:n.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",imports:n.APPLICATION_IMPORTS[m],endpoints:n.APPLICATION_ENDPOINTS[m]})),registry_path:"lean/registry.d/"+n.APPLICATION_PROJECT+".json",registry_key:n.APPLICATION_PROJECT,workflow_path:n.APPLICATION_WORKFLOW,endpoints:n.APPLICATION_AUDITS,imported_audit_inputs:n.APPLICATION_IMPORTED_AUDIT_INPUTS,audit_explicit_argument_counts:n.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:n.APPLICATION_PUBLIC_TYPES,audit_result_types:n.APPLICATION_RESULT_TYPES,source_audit_declarations:n.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:n.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:n.APPLICATION_FRESH_DEPENDENCIES,expected_fresh_modules:9,expected_fresh_replays:9,expected_audited_endpoints:13,expected_imported_project_modules:8,expected_restored_project_modules:45,expected_original_product_count:315,expected_installed_file_count:316,accepted_dependencies:d.APPLICATION_ACCEPTED_KEYS,imported_dependencies:d.APPLICATION_IMPORTED_KEYS,dependency_donors:d.APPLICATION_MODULE_DONORS,retained_not_imported_modules:d.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,acceptance_authorities:d.APPLICATION_ACCEPTANCE_AUTHORITIES,ownership_files:Object.keys(d.APPLICATION_OWNER_PINS),ownership_file_blobs:d.APPLICATION_OWNER_PINS,ownership_file_donors:d.APPLICATION_OWNER_DONORS,support_file_blobs:d.APPLICATION_SUPPORT_FILES,authority_helper_blobs:Object.fromEntries(Object.values(d.APPLICATION_AUTHORITY_HELPERS).map(r=>[r.path,r.git_blob])),donors:[p],live_ledger_donor:"continuation202",known_absent_accepted_ledger_keys:d.APPLICATION_KNOWN_ABSENT_KEYS,additional_ledger_membership:"OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",provenance_only_modules:d.APPLICATION_PROVENANCE_ONLY_MODULES,resource_limits:{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1},restorer_source_git_blob:pin.core};
 const md=uniq([...Object.keys(em),...Object.keys(a.manifest)]).filter(k=>!same(em[k],a.manifest[k]));
 check("all37 source-derived manifest fields including ordered lists",Object.keys(em).length===37&&md.length===0,{differences:md});
 check("NULL-base only remains unbound",a.manifest.base_commit===null&&!JSON.stringify({...a.manifest,base_commit:0}).includes(":null"));
 const imported=new Set(),freshEdges=[];
 function visit(m,path=[]){if(path.includes(m))throw Error("import cycle");const fresh=n.APPLICATION_MODULES.includes(m),imps=fresh?n.APPLICATION_IMPORTS[m]:d.APPLICATION_ACCEPTED_IMPORTS[m];if(!imps)throw Error("unbound import "+m);if(!fresh)imported.add(m);for(const z of imps){if(z==="Std"||z==="Lean")continue;if(fresh&&n.APPLICATION_MODULES.includes(z)){if(n.APPLICATION_MODULES.indexOf(z)>=n.APPLICATION_MODULES.indexOf(m))throw Error("fresh order");freshEdges.push([m,z]);}visit(z,[...path,m]);}}
 for(const m of n.APPLICATION_MODULES)visit(m);
 check("actual recursive import closure exactly8",imported.size===8&&same([...imported].sort(),[...n.APPLICATION_IMPORTED_MODULES].sort()),{modules:[...imported]});
 check("fresh topological DAG and5 internal edges",new Set(freshEdges.map(x=>JSON.stringify(x))).size===5);
 check("retained37 unimported and47 provenance-only are separate",d.APPLICATION_RETAINED_NOT_IMPORTED_MODULES.length===37&&d.APPLICATION_PROVENANCE_ONLY_MODULES.length===47);
 const boundaryRows=[];
 function binders(header){let t=header.replace(/^theorem\s+\w+\s*/,""),out=[];while(t.trimStart().startsWith("(")){t=t.trimStart();let depth=0,end=-1;for(let i=0;i<t.length;i++){if(t[i]==="(")depth++;else if(t[i]===")"&&--depth===0){end=i;break;}}if(end<0)throw Error("unclosed binder");const group=t.slice(1,end),colon=group.indexOf(":");if(colon<0)throw Error("binder type");out.push(...group.slice(0,colon).trim().split(/\s+/));t=t.slice(end+1);}return{names:out,result:t.trim().replace(/^:\s*/,"")};}
 for(let i=0;i<n.APPLICATION_MODULES.length;i++){
  const m=n.APPLICATION_MODULES[i],s=a.math[n.APPLICATION_BLOBS[m]],row=n.APPLICATION_IMPORTED_AUDIT_INPUTS[i],audit=a.math[row.git_blob];
  if(git(s)!==n.APPLICATION_BLOBS[m]||git(audit)!==row.git_blob)throw Error("source or audit identity");
  const imps=[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  if(!same(imps,n.APPLICATION_IMPORTS[m])||row.module!==m)throw Error("source imports");
  if([...audit.matchAll(/^example\b/gm)].length!==row.endpoints.length)throw Error("example count");
  for(const ep of row.endpoints){const h=n.APPLICATION_PUBLIC_TYPES[ep],short=ep.split(".").at(-1),eh=h.replace(/^theorem\s+\w+/,"example"),b=binders(h);
   if(count(s,h+" := by")!==1||count(audit,eh+" := by")!==1||b.names.length!==n.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]||b.result!==n.APPLICATION_RESULT_TYPES[ep])throw Error("complete boundary "+ep);
   const proof=audit.slice(audit.indexOf(eh+" := by")+eh.length+6).split(/^example\b/m)[0];
   const flat=proof.replace(/\s+/g," ");
   if(!flat.includes("exact "+ep+" "+b.names.join(" "))&&!flat.includes("exact "+short+" "+b.names.join(" ")))throw Error("full direct application "+ep);
   boundaryRows.push({endpoint:ep,explicit_arguments:b.names.length,binders:b.names,source_git_blob:n.APPLICATION_BLOBS[m],audit_git_blob:row.git_blob});
  }
 }
 check("all13 complete source and imported boundaries",boundaryRows.length===13);
 check("all182 explicit arguments and direct full applications",same(boundaryRows.map(x=>x.explicit_arguments),[23,10,10,23,10,10,10,23,10,10,23,10,10])&&boundaryRows.reduce((s,x)=>s+x.explicit_arguments,0)===182);
 const intakeFields=uniq([...f.checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(x=>x[1]));
 const auditFields=uniq([...f.checker.matchAll(/\bfull_audits\["([^"]+)"\]/g)].map(x=>x[1]));
 check("all37 direct intake fields have assignments",intakeFields.length===37&&intakeFields.every(k=>f.core.includes('state["'+k+'"] =')||f.core.includes('"'+k+'":')));
 check("all12 imported receipt fields have assignments",auditFields.length===12&&auditFields.every(k=>f.imported_runner.includes('receipt["'+k+'"] =')||f.imported_runner.includes('"'+k+'":')));
 check("one208 acquisition only",count(f.workflow,"uses: actions/download-artifact@v4")===1&&f.workflow.includes("continuation202_id")&&!/Download.*(?:202|205) artifact/.test(f.workflow));
 check("exact parent bound manifest bytes",git(a.parent_manifest_text)==="807cb3c59dab8026d03482f2272ce501a8423c4c");
 check("archived original result is reconstructed exactly",f.core.includes("require(acceptance == result,"));
 check("archived and current stat epochs remain distinct",f.core.includes('after == prepared["installed315_fingerprints"]')&&f.core.includes('== current["all315_product_fingerprints_after"]')&&f.core.includes('installed_file_fingerprint(root, name)'));
 check("no old proof invocation in restored input stage",!/(?:subprocess|os\.system|lake build|lean4export)/.test(f.core)&&f.core.includes('"compiler_invocations": 0')&&f.core.includes('"kernel_replay_invocations": 0'));
 check("full63 fresh outputs absent before installation",f.core.includes('len(target_products) == 63')&&f.core.includes('Fresh target product already exists: '));
 check("315 restored products and316 installed files",f.core.includes('len(install) == 315')&&f.core.includes('len(install) == 316')&&f.core.includes('len(state["installed_dependency_fingerprints"]) == 315'));
 check("only genuine original ledger bytes installed",f.core.includes('install[LEDGER] = original_ledger_raw')&&f.core.includes('"entries_synthesized": 0')&&f.core.includes('== original_ledger_raw'));
 check("nine current builds/replays and13 canonical endpoint audits",f.checker.includes('replay["module_count"] == replay["requested_replay_count"] == 9')&&f.checker.includes('report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 13'));
 check("one canonical verifier stage only",count(f.workflow,"tools/verify.py --changed")===1);
 check("imported examples do not output compiled objects",f.imported_runner.includes('command = ["lake", "env", "lean", str(local)]')&&!/["']-o["']|["']--o["']/.test(f.imported_runner));
 check("all378 products preserved across imported examples",f.imported_runner.includes('assert after == before')&&f.imported_runner.includes('all378_product_fingerprints_after')&&f.checker.includes('all378_product_fingerprints_before'));
 check("imported work has exactly18 source/log outputs",f.imported_runner.includes('for name in ("Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log")')&&f.imported_runner.includes('== expected_files'));
 check("per-file60 and total900 deadlines remain",f.imported_runner.includes('timeout=min(limits["audit_file_wall_seconds"], remaining)')&&f.imported_runner.includes("audit_deadline"));
 check("collector raw exports are bounded",f.collector.includes("49152")&&f.collector.includes("512 * 1024")&&f.collector.includes("1024 * 1024"));
 detail.files=ds;detail.parent_components=pd;detail.manifest_fields=Object.keys(em);detail.manifest_source_reconstruction={old38_modules:old.APPLICATION_ACCEPTED_MODULES,current45_modules:d.APPLICATION_ACCEPTED_MODULES,ownership_files:Object.keys(d.APPLICATION_OWNER_PINS),retained_not_imported:d.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,provenance_only:d.APPLICATION_PROVENANCE_ONLY_MODULES,accepted_keys:d.APPLICATION_ACCEPTED_KEYS,acceptance_authorities:d.APPLICATION_ACCEPTANCE_AUTHORITIES};
 detail.boundaries=boundaryRows;detail.old_import_closure=[...imported];detail.fresh_edges=uniq(freshEdges.map(x=>JSON.stringify(x))).map(x=>JSON.parse(x));detail.receipt_fields={intake:intakeFields,imported:auditFields};
 return {schema:"p196-nine-original208-independent-source-checks-v1",status:"PASS_SOURCE_ONLY",checks:checks.length,results:checks,detail,execution:{python_controller:0,lean:0,native:0,provider:0,artifacts:0,refs:0},qualifications:["Source review and pure-JavaScript source checks only; Python AST or controller execution is not claimed.","Original208 raw receipt bodies remain runtime acquisition and validation obligations; only immutable saved metadata, the saved whole log, and reviewed authority source were available here.","NULL base must be bound separately to the exact clean checkpoint before activation."]};
}
