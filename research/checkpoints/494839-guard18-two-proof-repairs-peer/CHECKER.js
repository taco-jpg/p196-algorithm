function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
function sha256Text(s){return sha256(utf8(s));}

function parseSimpleLean(source,module,H){
 const re=/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_]+)/gm,starts=[...source.matchAll(re)],out=[];
 for(let i=0;i<starts.length;i++){
  const m=starts[i],start=m.index;let stop=i+1<starts.length?starts[i+1].index:source.indexOf("\n#print axioms",start);
  if(stop<0)throw Error("Missing end boundary");
  let whole=source.slice(start,stop);const doc=whole.indexOf("\n/--");if(doc>=0)whole=whole.slice(0,doc);
  whole=whole.trimEnd();const end=start+whole.length;let eq=whole.indexOf(":=");if(eq<0)eq=whole.indexOf("\n  |");
  if(eq<0)throw Error("No declaration body "+m[3]);
  const header=whole.slice(0,eq).trimEnd(),prefix=m[0],rest=header.slice(prefix.length).trimStart();
  let depth=0,cut=-1;
  for(let j=0;j<rest.length;j++){const c=rest[j];if("({[".includes(c))depth++;else if(")}]".includes(c))depth--;else if(c===":"&&depth===0){cut=j;break;}}
  if(cut<0)throw Error("No result type "+m[3]);
  const binders=rest.slice(0,cut).trim(),type=rest.slice(cut+1).trim();
  const args=[];let j=0;
  while(j<binders.length){if(/\s/.test(binders[j])){j++;continue;}const open=binders[j],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("Binder syntax "+m[3]);let n=1,k=j+1;while(k<binders.length&&n){if(binders[k]===open)n++;if(binders[k]===close)n--;k++;}if(n)throw Error("Binder end");const group=binders.slice(j+1,k-1);if(open==="("){const p=group.indexOf(":");if(p<0)throw Error("Binder type");args.push(...group.slice(0,p).trim().split(/\s+/));}j=k;}
  out.push({module,source:H.textPin(source),kind:m[2],name:m[3],qualified_name:module+"."+m[3],visibility:m[1]?"private":"public",source_start_utf16:start,source_end_utf16:end,full_header:header,binders,return_type:type,full_type:binders?"∀ "+binders+",\n  "+type:type,full_declaration:whole,header_identity:H.textPin(header),declaration_identity:H.textPin(whole),explicit_arguments:args});
 }
 return out;
}

function runGuard19MeasuredRepairCore(M) {
 const C=[];const ck=(name,pass)=>C.push({name,pass:!!pass});const id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const batch=JSON.parse(M["08fb5202420f56b1c72c58dcc98ad668ba292dfe"]);
 const subjects=[
 {kind:"even",module:"P196.OriginalArithmeticGuard.EvenHeadOneContinuation",current:"d8b1701a736363c1f721958da05b2403fa091a94",inverse:"4364778f99a10050d4db0a5262c9a9c3ba68f67c",old:"3a810d98b67a321cb7caa99a09a7e890981e3fb0",stdout:"ec5aa8328a8cd5d70fd5e2927e15ad33a0ea8212",driver:"9b512ae63070c89be171d50c0dc90b96667d81c3",prior_api:"207abfa4b786cd94ac582fe7bc06bb9c6d8cbfbf",prior_peer:"08b45c0cf235e4e083ba011b8ad4ba376b18a979",changed:"signed_stock_update",decls:33,types:24,audits:18},
 {kind:"transfer",module:"P196.OriginalArithmeticGuard.GrowingCollarNineActualTransfer",current:"ae63554b5587bc88ef9972c04cd1bc1ff0d7734c",inverse:"43651c5320bec3e13c6151af10e7bd4b28d21955",old:"4a27615e3a2f72eadf3e99810e537db5b332772f",stdout:"7fced0af041d53acb41aea0e03ef8a090d5084cf",driver:"60c87e6f75e58a08a326371147c22d482fbeb4eb",prior_api:"0d5dd2a0f22aeda5206197a346330f011b603e9e",prior_peer:"7cf0ab3d2da2b8be89752a090279af0d9fd710a0",changed:"tenth_zero_encodings",decls:25,types:20,audits:11}
 ];
 const labels=s=>Array.from(s.matchAll(/^\s*#print axioms\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 for(const x of subjects){for(const k of ["current","inverse","stdout","driver","prior_api","prior_peer"])ck(x.kind+" whole "+k,typeof M[x[k]]==="string"&&textPin(M[x[k]]).git_blob===x[k]);
  const d=JSON.parse(M[x.inverse]),s=M[x.current],b=d.before_text,drv=M[x.driver],q=batch.results.find(y=>y.module===x.module);
  ck(x.kind+" old source identity",equal(textPin(b),id(d.before))&&d.before.git_blob===x.old);
  ck(x.kind+" current source identity",equal(textPin(s),id(d.after))&&d.after_text===s);
  ck(x.kind+" exact old/new identity change",x.old!==x.current&&!batch.results.some(y=>y.source.git_blob===x.current));
  ck(x.kind+" original measured reject",q.status==="REJECTED"&&q.usable_fresh_object===false&&q.original.exit_code===1&&q.original.original_invocations===1&&q.source.git_blob===x.old);
  ck(x.kind+" exact diagnostic",equal(textPin(M[x.stdout]),id(d.original_stdout))&&textPin(M[x.stdout]).bytes===q.original.stdout.bytes&&textPin(M[x.stdout]).sha256===q.original.stdout.sha256&&d.original_stdout.git_blob===x.stdout);
  ck(x.kind+" no original type invocation",q.imported_type_audit===undefined);
  ck(x.kind+" empty original stderr",q.original.stderr.bytes===0&&q.original.stderr.sha256===textPin("").sha256);
  ck(x.kind+" sole patch region",d.operations.length===1&&d.changed_declaration===x.changed);
  let v=b;for(const[o,op]of d.operations.entries()){ck(x.kind+" forward region "+o,v.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);v=v.slice(0,op.before_start_utf16)+op.after+v.slice(op.before_start_utf16+op.before.length);}
  ck(x.kind+" whole forward",v===s);
  for(const[o,op]of [...d.operations].reverse().entries()){ck(x.kind+" reverse region "+o,v.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);v=v.slice(0,op.after_start_utf16)+op.before+v.slice(op.after_start_utf16+op.after.length);}
  ck(x.kind+" whole reverse",v===b);
  const old=parseSimpleLean(b,x.module,{textPin}),cur=parseSimpleLean(s,x.module,{textPin});
  ck(x.kind+" declaration counts",old.length===x.decls&&cur.length===x.decls&&cur.filter(y=>y.visibility==="public").length===x.types);
  for(let i=0;i<old.length;i++){ck(x.kind+" full header "+old[i].name,old[i].full_header===cur[i].full_header&&old[i].visibility===cur[i].visibility);ck(x.kind+" full type "+old[i].name,old[i].full_type===cur[i].full_type);if(old[i].name!==x.changed)ck(x.kind+" untouched whole declaration "+old[i].name,old[i].full_declaration===cur[i].full_declaration);}
  ck(x.kind+" current changed body only",old.filter((y,i)=>y.full_declaration!==cur[i].full_declaration).map(y=>y.name).join(",")===x.changed);
  ck(x.kind+" exact imports/options",equal(b.split("\n").filter(z=>/^(import |open |namespace |set_option )/.test(z)),s.split("\n").filter(z=>/^(import |open |namespace |set_option )/.test(z))));
  ck(x.kind+" ordered audits unchanged",equal(labels(b),labels(s))&&labels(s).length===x.audits);
  ck(x.kind+" exact driver retained",equal(id(d.unchanged_imported_type_driver),textPin(drv)));
  ck(x.kind+" complete driver types",Array.from(drv.matchAll(/^\s*example\b/gm)).length===x.types);
  ck(x.kind+" exact driver audit labels",s.includes("namespace "+x.module+"\n")&&equal(labels(drv),labels(s).map(n=>n.includes(".")?n:x.module+"."+n)));
  ck(x.kind+" no fresh admit/sorry/native_decide",!/\b(?:sorry|admit|native_decide)\b/.test(s));
  ck(x.kind+" exact historical API",d.historical_api===x.prior_api);
  const peer=JSON.parse(M[x.prior_peer]);ck(x.kind+" prior whole peer subject",peer.source.git_blob===x.old&&String(peer.status).startsWith("CLOSED"));
  ck(x.kind+" original failed audit preserved",M[x.stdout].includes(x.changed+"' depends on axioms: [sorryAx]"));
 }
 const newer=JSON.parse(M["4364778f99a10050d4db0a5262c9a9c3ba68f67c"]),older=JSON.parse(M["672358c1c559e1fc7ed872c819f22782e4e458db"]);
 ck("metadata-only historical API correction",Object.keys(older).filter(k=>k!=="historical_api").every(k=>equal(older[k],newer[k]))&&newer.before_text===older.before_text&&newer.after_text===older.after_text&&!!newer.metadata_correction);
 const basic=M["7969ed1c88b60c8b8d9b7d4e1b2143315b757376"],lemmas=M["a1960d7f754834cdbd94473d1b0b519c13529a45"];
 ck("exact SDK addition definition",basic.includes("protected def add (m n : @& Int) : Int :=")&&basic.includes("| ofNat m, ofNat n => ofNat (m + n)"));
 ck("exact SDK cancel declaration",lemmas.includes("protected theorem add_sub_cancel (a b : Int) : a + b - b = a :="));
 ck("Even precise definitional change and symmetry",M[subjects[0].current].includes("rw [Nat.mul_add, Nat.mul_one]\n  change Int.ofNat (2 * k) = (Int.ofNat (2 * k) + 2) - 2\n  exact (Int.add_sub_cancel (Int.ofNat (2 * k)) 2).symm"));
 const api=JSON.parse(M[subjects[1].prior_api]);for(const k of ["expand","Reduced","P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer.stockWord","P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenthWord","P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate.tenthZero"]){const a=api.direct_contracts.filter(y=>y.name===k);ck("unique retained contract "+k,a.length===1);if(a.length===1)ck("literal retained contract "+k,typeof M[a[0].source.git_blob]==="string"&&M[a[0].source.git_blob].includes(a[0].literal.trimEnd()));}
 ck("Transfer unfolds exact measured predicates",M[subjects[1].current].includes("simp [tenthResidualZeroRuns, tenthInputZeroRuns, Reduced, expand,\n    tenthWord, tenthZero, stockWord]"));
 return {schema:"P196_GUARD18_TWO_MEASURED_REPAIRS_CORE_PEER_CHECKS_V1",status:"CORE_REVIEWED_FINAL_API_PENDING",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),counts:{whole_named_declarations:58,unchanged_headers:58,unchanged_other_bodies:56,public_types:44,ordered_audits:29},source_execution:0,provider_execution:0,original_endpoint_acquisitions:0};
}
function runGuard19MeasuredRepairApi(M){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),id=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),J=p=>JSON.parse(M[p]);
 const E=J("9310ed69968d5582f3e8e148eccbe3c2ed3c84e4"),R=J("8bb5fc55dc926d18a49f54379aa2c337cb059895"),B=J(E.original.batch.git_blob),K=J(E.original.cache.git_blob),A=J(E.original.root_adoption.git_blob),I=J(E.original.inventory.git_blob);
 ck("actual Root admission joins",A.root_review.git_blob===E.original.root_review.git_blob&&A.inventory.git_blob===E.original.inventory.git_blob&&A.batch.git_blob===E.original.batch.git_blob&&A.cache.git_blob===E.original.cache.git_blob&&A.provider_or_source_replay===0);
 ck("original3 pass2 rejected",A.accepted.length===3&&A.failed.length===2&&A.held.length===0&&A.uninvoked.length===0);
 ck("exact original inventory",I.run_id===53014964391&&I.job_id===164153765985&&I.head===E.original.head&&I.original_run_reexecutions===0&&I.files.length===I.file_count);
 const ip=new Map(I.files.map(x=>[x.pin.git_blob,x.pin]));
 for(const x of E.subjects){const q=B.results.find(t=>t.source.git_blob===x.original_source.git_blob);
  for(const k of ["original_stdout","original_receipt","original_qualified","consumption_marker","process_marker"]){const p=x[k];ck(x.key+" full original "+k,equal(textPin(M[p.git_blob]),id(p))&&equal(id(ip.get(p.git_blob)),id(p)));}
  ck(x.key+" exact rejected receipt",equal(J(x.original_receipt.git_blob),q.original)&&equal(J(x.original_qualified.git_blob),q)&&q.status==="REJECTED"&&!q.usable_fresh_object);
  ck(x.key+" exact original stdout",x.original_stdout_text===M[x.original_stdout.git_blob]);
  const c=J(x.consumption_marker.git_blob),p=J(x.process_marker.git_blob);
  ck(x.key+" consumed once",c.reentry_allowed===false&&c.target.source.git_blob===x.original_source.git_blob&&p.source.git_blob===x.original_source.git_blob&&p.new_guard_source_compiler_invocations===1);
  ck(x.key+" new source uncompiled",x.fresh_native_status==="UNCOMPILED"&&x.original_reentry_allowed===false&&!ip.has(x.fresh_source.git_blob));
 }
 const D=new Map(R.dependencies.map(x=>[x.module,x]));let n=0,e=0;
 ck("readiness exact54",D.size===54&&R.dependencies.length===54&&R.counts.native_dependency_union===33&&R.counts.external_dependency_union===21);
 ck("readiness current authority",R.current_authority.cache.git_blob===E.original.cache.git_blob&&R.current_authority.root_adoption.git_blob===E.original.root_adoption.git_blob);
 for(const x of R.dependencies){const q=K.restored_rows[x.cache_row_index];ck("dependency source "+x.module,!!q&&q.module===x.module&&equal(id(x.source),id(q.source)));ck("dependency object "+x.module,!!q&&equal(x.object,q.object));if(x.cache_row_index>=62){e++;ck("external scope "+x.module,equal(x.verification_scope,q.origin)&&x.verification_scope.full_public_type_audits_granted===0);}else{n++;ck("native scope "+x.module,x.verification_scope.no_additional_public_type_claim===true);}}
 ck("33+21 exact scopes",n===33&&e===21);
 const cfg=[["even","810f75b97f418f87cd88e507ddb7c74278951ade","207abfa4b786cd94ac582fe7bc06bb9c6d8cbfbf"],["cofinal","e09268c0da7633ba47bbb5ab66324e8771241b0c","0d5dd2a0f22aeda5206197a346330f011b603e9e"]],union=new Set();
 for(const[k,ap,op]of cfg){const a=J(ap),o=J(op),r=R.subjects.find(x=>x.key===k),v=E.subjects.find(x=>x.key===k),is=k==="even",s=M[v.fresh_source.git_blob],driver=is?a.public_type_audit:a.public_type_driver,oldDriver=is?o.public_type_audit:o.public_type_driver;
  ck(k+" exact API source",equal(id(a.subject.source),id(v.fresh_source))&&(is?a.source_text:a.subject.source_text)===s);
  ck(k+" measured evidence inverse",a.current_measured_repair.evidence.git_blob==="9310ed69968d5582f3e8e148eccbe3c2ed3c84e4"&&equal(id(a.current_measured_repair.whole_inverse),id(v.whole_inverse)));
  ck(k+" no new admission",a.status==="SOURCE_ONLY_GUARD18_MEASURED_REPAIR_UNCOMPILED"&&a.current_measured_repair.original_source_reentry===false);
  ck(k+" historical current API",a.prior_current_api.pin.git_blob===op&&a.prior_current_api.original_source_status==="GUARD18_REJECTED");
  ck(k+" whole driver literal",equal(driver,oldDriver)&&driver.source_text===M[v.unchanged_driver.git_blob]&&equal(id(driver.source),id(v.unchanged_driver)));
  ck(k+" direct contracts literal",equal(is?a.direct_defining_contracts:a.direct_contracts,is?o.direct_defining_contracts:o.direct_contracts));
  ck(k+" scope literal",equal(is?a.scope:a.mathematical_scope,is?o.scope:o.mathematical_scope));
  ck(k+" readiness source/type pins",r.source_text===s&&equal(id(r.source),id(v.fresh_source))&&equal(id(r.unchanged_public_type_audit.source),id(v.unchanged_driver)));
  const ready=new Set();for(const name of r.dependency_topological_order){const z=D.get(name);ck(k+" topological "+name,!!z&&!ready.has(name)&&z.imports.every(t=>t==="Std"||ready.has(t)));ready.add(name);union.add(name);}
  ck(k+" direct imports closed",r.imports.every(x=>ready.has(x))&&ready.size===r.dependency_counts.qualified_dependencies);
  const aa=is?a.own_declarations:a.declarations,oo=is?o.own_declarations:o.declarations;
  ck(k+" complete declaration count",aa.length===oo.length&&aa.length===(is?33:25));
  for(let i=0;i<aa.length;i++){const z=aa[i],p=oo[i];ck(k+" literal API header "+z.name,z.header===p.header);if(is){ck(k+" exact API offset/type "+z.name,s.slice(z.source_utf16_start,z.source_utf16_start+z.header.length)===z.header&&equal(z.binders,p.binders)&&z.result_type===p.result_type&&z.header_sha256===p.header_sha256);}else{ck(k+" full API declaration "+z.name,s.slice(z.source_start_utf16,z.source_end_utf16)===z.full_declaration&&equal(textPin(z.full_declaration),id(z.declaration_identity))&&equal(textPin(z.header),id(z.header_identity)));}}
  if(is){const old=new Map(o.complete_source_closure.modules.map(x=>[x.module,x]));for(const z of a.complete_source_closure.modules){ck("Even complete closure source "+z.module,equal(textPin(z.source_text),id(z.source)));if(z.module!==a.subject.module){const p=old.get(z.module),q=D.get(z.module);ck("Even provider unchanged "+z.module,p&&z.source_text===p.source_text&&q&&equal(id(z.source),id(q.source))&&equal(z.object,q.object));}else ck("Even own closure uncompiled",z.source_text===s&&z.object===null);}}
  else ck("Cofinal whole owner references retained",equal(a.whole_owner_references,o.whole_owner_references));
 }
 ck("dependency union exact",union.size===54&&[...D.keys()].every(x=>union.has(x)));
 return{schema:"P196_GUARD18_TWO_MEASURED_REPAIRS_API_PEER_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),source_execution:0,provider_execution:0,original_endpoint_acquisitions:0};
}
function runGuard19RepairDelivery(M){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),J=p=>JSON.parse(M[p]);
 const map=J("20bcba4cf9705d8b0a6ed87c15331ef401984d03"),append=J("a2ef86b75b6421768ca76d54f8361fc1fd95267e"),index=J("46c0d156f8f35eb52496e93fb37a68852c76ecf3"),handoff=J("511c032b61e469c8c35b647891ba23031a7b1cfb"),types=J("cf207a9ef2d0364dc48aaa24670832ad949d0858"),old=J("85ad6e336ece334fe9e28de21bf561b710ec241c");
 const files=[...map.files,...append.files];ck("author22 unique paths",files.length===22&&new Set(files.map(x=>x.path)).size===22&&map.count===20&&append.total_count===22);
 for(const x of files){const p=textPin(M[x.sha]);ck("full readback "+x.path,p.git_blob===x.sha&&p.bytes===x.bytes&&p.sha256===x.sha256);ck("plain blob path "+x.path,x.mode==="100644"&&x.type==="blob"&&x.path.startsWith(map.root)&&!x.path.includes("ACTIVATE"));}
 ck("index readiness",index.readiness.git_blob==="8bb5fc55dc926d18a49f54379aa2c337cb059895"&&index.original_evidence.git_blob==="9310ed69968d5582f3e8e148eccbe3c2ed3c84e4"&&index.literal_target_and_type_append.git_blob==="cf207a9ef2d0364dc48aaa24670832ad949d0858");
 ck("handoff exact index/map",handoff.index.git_blob==="46c0d156f8f35eb52496e93fb37a68852c76ecf3"&&handoff.map.git_blob==="20bcba4cf9705d8b0a6ed87c15331ef401984d03");
 ck("complete type append counts",types.entries.length===2&&equal(types.counts,{sources:2,source_bytes:30443,public_types:44,ordered_audits:29}));
 for(const x of types.entries){const z=index.modules.find(q=>q.module===x.target.module),a=J(z.api.git_blob),o=old.new_modules.find(q=>q.module===x.target.module),src=M[z.source.git_blob],drv=M[z.driver.git_blob],rows=x.full_public_types.rows,decls=a.own_declarations||a.declarations;
  ck(x.key+" current target/source",equal(id(x.target.source),id(z.source))&&x.full_public_types.source.git_blob===z.source.git_blob&&x.full_public_types.module===z.module);
  ck(x.key+" exact inverse",x.inverse.git_blob===z.inverse.git_blob);
  ck(x.key+" exact driver",equal(id(x.driver.source),id(z.driver))&&x.driver_text===drv&&equal(x.target.public_type_audit,x.driver));
  ck(x.key+" complete labels/count",rows.length===z.types&&x.target.public_type_count===z.types&&x.target.audits.length===z.audits&&equal(x.target.audits,x.driver.audits));
  ck(x.key+" literal source labels",equal(src.split("\n").filter(s=>s.startsWith("#print axioms ")),x.target.literal_ordered_audits));
  ck(x.key+" literal driver labels",equal(drv.split("\n").filter(s=>s.startsWith("#print axioms ")),x.driver.literal_ordered_audits));
  for(let i=0;i<rows.length;i++){const r=rows[i],p=o.rows[i],d=decls.find(q=>(q.full_name||q.qualified_name)===r.name);
   ck(x.key+" full type unchanged "+r.name,["module","name","kind","full_type","driver_full_type","complete_type_header","full_type_representation","example"].every(k=>equal(r[k],p[k])));
   ck(x.key+" current API declaration "+r.name,!!d&&equal(r.author_declaration,d)&&r.source_start_utf16===(d.source_utf16_start??d.source_start_utf16));
  }
 }
 return {schema:"P196_GUARD18_TWO_MEASURED_REPAIRS_DELIVERY_PEER_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.pass),author_files_read_back:22,source_execution:0,provider_execution:0};
}
function runGuard18TwoProofRepairsPeer(rawBySha) {
 const groups={core:runGuard19MeasuredRepairCore(rawBySha),api:runGuard19MeasuredRepairApi(rawBySha),delivery:runGuard19RepairDelivery(rawBySha)};
 return {schema:"P196_GUARD18_TWO_MEASURED_REPAIRS_WHOLE_PEER_CHECKS_V1",status:"CLOSED_STATIC_SOURCE_ONLY",comparisons:Object.values(groups).reduce((n,x)=>n+x.comparisons,0),findings:Object.entries(groups).flatMap(([group,x])=>x.findings.map(f=>({group,...f}))),groups,source_execution:0,provider_execution:0,original_endpoint_acquisitions:0};
}
