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



function verifyFixed22Inventory(z) {
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const count=(s,t)=>s.split(t).length-1;
 const ident=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
 function ck(name,ok,detail=null){if(!ok)throw Error(name+(detail?": "+JSON.stringify(detail):""));checks.push({name,pass:true,detail});}
 function sameIdentity(s,r){const q=ident(s);return q.bytes===r.bytes&&q.computed_git_blob===(r.git_blob||r.computed_git_blob)&&q.sha256===r.sha256;}
 const imports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 function strings(x,out=[]){if(typeof x==="string")out.push(x);else if(x&&typeof x==="object")for(const v of Object.values(x))strings(v,out);return out;}
 function getHeader(s,name){const m=new RegExp("^theorem "+name+"(?=[\\s(])","m").exec(s);if(!m)throw Error("missing theorem "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("missing source proof boundary "+name);return s.slice(m.index,end);}
 function splitHeader(h){const name=h.match(/^theorem\s+(\S+)/)[1],start=("theorem "+name).length,groups=[];let stack=[],at=-1,colon=-1;
   for(let i=start;i<h.length;i++){const c=h[i];if("([{".includes(c)){if(!stack.length)at=i;stack.push(c);}else if(")]}".includes(c)){const left=stack.pop();if("([{"[")]}".indexOf(c)]!==left)throw Error("caller delimiter mismatch");if(!stack.length)groups.push(h.slice(at+1,i));}else if(c===":"&&!stack.length){colon=i;break;}}
   if(colon<0)throw Error("missing result colon");
   return {name,args:groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/)),result:h.slice(colon+1).trim(),caller:h.slice(start,colon)};
 }
 const originalPins={input:"8f2a49593588f935b5e1b68709bea8bd11643078",index:"f24198ad9565e148c9fbc547089f721815c69455",verifier:"033cab365773ff2a3c35d9fce82165dcea8e219d",checks:"2ac54d6f1c4c132cd99803a3830791e94bd6b4d4"};
 for(const [k,p] of Object.entries(originalPins)){const field=k==="input"?"author_input_raw":k==="index"?"author_index_raw":k==="verifier"?"author_verifier_raw":"author_checks_raw";ck("immutable complete author "+k,gitBlob(z[field])===p);}
 const x=JSON.parse(z.author_input_raw),idx=JSON.parse(z.author_index_raw),author=JSON.parse(z.author_checks_raw);
 ck("author1045 observed exact reproduction",author.checks_passed===1045&&z.observed_author_reproduction.count===1045&&z.observed_author_reproduction.structured_exact===true&&z.observed_author_reproduction.serialized_bytes_exact===true&&z.observed_author_reproduction.computed_output_git===originalPins.checks);
 ck("no execution or custody operation",eq(z.operations,{provider_acquisitions:0,native_runs:0,ref_actions:0,host_changes:0}));
 ck("authorship is disclosed",z.authorship_disclosure.reviewer==="/root/zero_gap_review"&&eq(z.authorship_disclosure.authored_selected_sources,["507eea9eaeac8ec55925169f6c1ba8dbc7b72d71","2a800f2dfb4351ba1818896e875a3693774a6ab4"])&&z.authorship_disclosure.scope.includes("Not a new authorship-independent"));
 const inv=x.inverse,files=Object.fromEntries(inv.pairs.map(p=>[p.name,p.after])),pathBodies=Object.fromEntries(inv.pairs.map(p=>[p.path,p.after]));
 ck("68 whole assembly pairs",inv.pairs.length===68&&new Set(inv.pairs.map(p=>p.name)).size===68&&new Set(inv.pairs.map(p=>p.path)).size===68);
 let stages=0,copies=0,creates=0;
 for(const p of inv.pairs){
   ck("whole before/after identities "+p.name,sameIdentity(p.before,p.before_identity)&&sameIdentity(p.after,p.after_identity)&&p.path===x.directory+"/"+p.name);
   let body=p.before;
   for(const st of p.stages){const removed=p[st.removed_field],inserted=p[st.inserted_field];if(body.slice(st.position,st.position+removed.length)!==removed)throw Error("forward preimage "+p.name);body=body.slice(0,st.position)+inserted+body.slice(st.position+removed.length);stages++;}
   const forward=body===p.after;
   for(const st of p.stages.slice().reverse()){const removed=p[st.inserted_field],inserted=p[st.removed_field];if(body.slice(st.position,st.position+removed.length)!==removed)throw Error("inverse preimage "+p.name);body=body.slice(0,st.position)+inserted+body.slice(st.position+removed.length);}
   ck("complete reversible assembly "+p.name,forward&&body===p.before&&p.stages.length===1&&p.stages[0].position===0);
   if(p.kind==="immutable_existing_blob_copy"){copies++;if(p.before!==p.after||gitBlob(p.before)!==p.origin_git_blob)throw Error("copy changed "+p.name);}
   else {creates++;if(p.before!==""||p.origin_git_blob!==null)throw Error("new metadata preimage "+p.name);}
 }
 ck("57 byte-identical copies and11 metadata creations",copies===57&&creates===11&&stages===68&&inv.source_mutations===0&&inv.audit_mutations===0&&inv.scope.includes("not an original proof-creation inverse"));
 ck("assembly inverse pin",gitBlob(JSON.stringify(inv,null,2)+"\n")==="5bb74cc246d31090fcbd1247ee01cc18996307c9");
 ck("missing original mirror7 inverse stays NULL",inv.original_mirror7_author_inverse===null);
 const meta=Object.fromEntries(Object.entries(files).filter(([k])=>k.endsWith(".json")).map(([k,b])=>[k,JSON.parse(b)]));
 const si=meta["SourceInventory.json"],api=meta["FullPublicAPI.json"],ft=meta["FullPublicTypes.json"],defs=meta["SourceDefinitions.json"],dag=meta["ImportClosure.json"],dep=meta["DependencyRequirements.json"],td=meta["TargetDefinitions.json"],prov=meta["Provenance.json"],registry=meta["Registry.json"][x.project],inventory=meta["Inventory.json"];
 for(const [name,r] of Object.entries(idx.artifacts))if(Object.hasOwn(files,name))ck("sealed metadata identity "+name,sameIdentity(files[name],r));
 const expectedFresh=[
 ["ZeroGapGrowingNineCorridorFirstDeparture","0fe57aee29e7423938d8b60a2af8adb9fea6de10"],
 ["ZeroGapActualFiveTwoSevenNineFirstDeparture","643057d6a4f06490c09a3438864e093ece3d9320"],
 ["ZeroGapSixteenDepartureNextTargetLow","50aea3e723c81869faf7758b1f6447c1acac1270"],
 ["ZeroGapActualFiveTwoSevenNineSixteenNextLow","b93ebaf5d90d95da12aae09b7411fe9e10455ccc"],
 ["ZeroGapActualFiveTwoSevenNineEarlierFirstHigh","f27964987062a5d989ad7db8163a71ed46d4eb87"],
 ["ZeroGapSource35FirstDepartureRestriction","d4eae666d9f8719a5a9077cfe6d4769f6e12f769"],
 ["ZeroGapActualSource35FirstDepartureRestriction","bd61465447976ca08b85d59c4fddc560e0a98f8f"],
 ["ZeroGapFirstFourteenSilentNineSuccessor","b07936a74528e567586536d967627390a55c33ea"],
 ["ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine","32f999dd4fd116deecc83315763c5e621a2666ed"],
 ["ZeroGapMirrorNineCorridorFirstDeparture","e1afccc2911805d9f5d9401f5c75ad8c7afc9c81"],
 ["ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture","4b366d86b4ca1320c788607e02ed26341ce9b906"],
 ["ZeroGapEighteenDepartureReflectedPorts","c76a1c50ce7429a4db18aac48aa4a74e439d9063"],
 ["ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts","b698b629b2b1284013695a299a5df6935b26d2c0"],
 ["ZeroGapActualSource35FirstDepartureCombinedBounds","2c399ec02dad05f5b9f517e1357cb39e7523aa12"],
 ["ZeroGapSource35NextGrowingOutput","8fa8dd9969f81b1e285568e90e2e0f3447a70f9b"],
 ["ZeroGapActualSource35NextGrowingOutput","22264a3314a5dc9af5a1a1e6137de5bf03ea936d"],
 ["ZeroGapMirrorFourSilentNineSuccessor","4ac8bb6ee1dce19ee907317c24367d67a2f95e32"],
 ["ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine","eee7f58c361377bb4fb68506eb17bc15199b3552"],
 ["ZeroGapMirrorNineForwardDeparture","507eea9eaeac8ec55925169f6c1ba8dbc7b72d71"],
 ["ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture","2a800f2dfb4351ba1818896e875a3693774a6ab4"],
 ["ZeroGapMirrorSevenNextNonNine","ba24e15d988e2222866c565ea7793ad3ce259420"],
 ["ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine","e949074bf0695e95b6683608d690fe76c57c7708"]
 ].map(([name,git_blob])=>({module:"P196.Actual196NongrowthAdjacency."+name,git_blob}));
 ck("exact fixed22 selection and order",eq(x.selected_targets.map(t=>({module:t.module,git_blob:t.git_blob})),expectedFresh));
 const fresh=expectedFresh.map(t=>t.module),freshSet=new Set(fresh),rows=Object.fromEntries(si.rows.map(r=>[r.module,r]));
 ck("exact35 selected project sources",si.rows.length===35&&x.selected_sources.length===35&&new Set(si.rows.map(r=>r.module)).size===35&&eq(x.selected_sources.map(r=>r.module).slice().sort(),Object.keys(rows).sort()));
 const sources={},audits={};
 for(const r of si.rows){
   const body=files[r.relative_copy];sources[r.module]=body;
   ck("selected source bytes "+r.module,typeof body==="string"&&sameIdentity(body,r)&&r.checkpoint_path===x.directory+"/"+r.relative_copy&&r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean");
   ck("actual import lines "+r.module,eq(imports(body),r.imports)&&x.selected_sources.some(s=>s.module===r.module&&s.git_blob===r.git_blob&&s.role===r.role));
   if(z.preexisting_comparison_sources[r.module])ck("prior-held source correspondence "+r.module,z.preexisting_comparison_sources[r.module].some(ref=>sameIdentity(body,ref)));
 }
 ck("32 independently held source references",Object.keys(z.preexisting_comparison_sources).length===32);
 const expectedStatuses=z.expected_prerequisite_statuses;
 ck("prior8 plus conditional5 reference split",expectedStatuses.length===13&&expectedStatuses.filter(r=>r.status==="previously_accepted_prerequisite").length===8&&expectedStatuses.filter(r=>r.status.startsWith("conditional_")).length===5);
 for(const r of expectedStatuses)ck("exact prerequisite identity and role "+r.module,rows[r.module]?.git_blob===r.git_blob&&rows[r.module].role===(r.status.startsWith("conditional_")?"conditional_exact_nine_prerequisite":r.status));
 ck("fresh source status has no old prerequisite",fresh.every(m=>rows[m].role==="fresh_target")&&si.rows.filter(r=>r.role==="fresh_target").length===22);
 ck("source inventory counts",si.modules===35&&si.fresh_modules===22&&si.previously_accepted_prerequisites===8&&si.conditional_prerequisites===5);
 ck("twenty-two complete audit copies",x.selected_audits.length===22&&td.APPLICATION_IMPORTED_AUDIT_INPUTS.length===22);
 for(const [n,r] of td.APPLICATION_IMPORTED_AUDIT_INPUTS.entries()){
   const b=pathBodies[r.path];audits[r.module]=b;
   ck("audit raw identity "+r.module,typeof b==="string"&&gitBlob(b)===r.git_blob&&utf8(b).length===r.bytes&&r.module===fresh[n]&&x.selected_audits[n].module===r.module&&x.selected_audits[n].git_blob===r.git_blob);
   ck("audit import and retained example count "+r.module,eq(imports(b),[r.module])&&(b.match(/^example\b/gm)||[]).length===r.endpoints.length&&r.proof_delimiter===":= by");
   if(z.preexisting_comparison_audits[r.module]){
     const exact=z.preexisting_comparison_audits[r.module].some(ref=>sameIdentity(b,ref)),c=z.historical_audit_correction;
     if(r.module===c.module){
       ck("historical namespace-only audit correction",gitBlob(c.before)==="3530253b95a283a9a9f30c7dddd853e8ff273b56"&&gitBlob(c.after)==="e197e44ec02683a17002f60510ad311ee27cd937"&&c.from===""&&c.to==="open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture\n"&&c.before.slice(0,c.position)+c.to+c.before.slice(c.position)===c.after&&b===c.after&&z.preexisting_comparison_audits[r.module].some(ref=>sameIdentity(c.before,ref)));
     }else ck("prior-held audit correspondence "+r.module,exact);
   }
 }
 ck("fifteen previously held full audit references",Object.keys(z.preexisting_comparison_audits).length===15);
 ck("corrected first-non9 audit selected",gitBlob(audits[fresh[0]])==="e197e44ec02683a17002f60510ad311ee27cd937"&&!x.selected_audits.some(r=>r.git_blob==="3530253b95a283a9a9f30c7dddd853e8ff273b56"));
 ck("all24 endpoint records",api.endpoints.length===24&&api.full_endpoints===24&&api.explicit_arguments===382&&ft.full_endpoints===24&&ft.full_explicit_arguments===382);
 const originStrings={};
 for(const [family,a] of Object.entries(x.origin_apis)){ck("twelve original API raw identities "+family,gitBlob(a.raw)===a.git_blob);originStrings[family]=strings(JSON.parse(a.raw));}
 ck("all twelve family API bodies present",Object.keys(x.origin_apis).length===12);
 const endpointNames=[],argumentCounts=[],originWhitespace=[];
 for(const e of api.endpoints){
   const source=sources[e.module],audit=audits[e.module],h=getHeader(source,e.theorem_name),p=splitHeader(h);
   ck("complete source declaration "+e.endpoint,h===e.source_header&&e.full_header===h&&count(source,h+":= by")===1&&e.git_blob===gitBlob(source)&&e.endpoint===e.module+"."+e.theorem_name);
   ck("full result and explicit caller order "+e.endpoint,p.result===e.full_result.trim()&&eq(p.args,e.argument_order)&&p.args.length===e.arity&&e.source_proof_delimiter===":= by",p.args.length);
   const eh="example"+h.slice(("theorem "+e.theorem_name).length);
   ck("complete literal imported statement "+e.endpoint,eh===e.full_example_header&&count(audit,eh+":= by")===1&&e.audit_proof_delimiter===":= by"&&e.audit_git_blob===gitBlob(audit));
   const normalized=audit.replace(/\s+/g," "),application=e.theorem_name+" "+e.argument_order.join(" ");
   ck("all caller arguments applied in order "+e.endpoint,normalized.includes(application));
   ck("original API header retained without strengthening "+e.endpoint,originStrings[e.family].includes(e.origin_api_header)&&e.origin_api_git_blob===x.origin_apis[e.family].git_blob&&e.origin_api_header.trimEnd()===h.trimEnd()&&e.origin_header_exact===(e.origin_api_header===h));
   if(!e.origin_header_exact)originWhitespace.push(e.endpoint);
   ck("full type and target maps "+e.endpoint,ft.source_headers[e.endpoint]===h&&ft.imported_example_headers[e.endpoint]===eh&&ft.result_types[e.endpoint]===e.full_result&&eq(ft.argument_orders[e.endpoint],e.argument_order)&&ft.argument_counts[e.endpoint]===e.arity&&ft.proof_delimiters[e.endpoint]===":= by"&&td.APPLICATION_PUBLIC_TYPES[e.endpoint]===h&&td.APPLICATION_RESULT_TYPES[e.endpoint]===e.full_result&&td.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e.endpoint]===e.arity&&td.APPLICATION_AUDIT_DELIMITERS[e.endpoint]===":= by");
   ck("literal source identity and canonical path "+e.endpoint,sameIdentity(source,e.source_identity)&&e.canonical_path===rows[e.module].canonical_path&&pathBodies[e.audit_path]===audit);
   endpointNames.push(e.endpoint);argumentCounts.push(e.arity);
 }
 ck("derived24 full endpoints and382 args",new Set(endpointNames).size===24&&argumentCounts.reduce((a,b)=>a+b,0)===382);
 for(const m of fresh){
   const names=[...sources[m].matchAll(/^theorem\s+(\S+)/gm)].map(a=>m+"."+a[1]);
   ck("all public theorem declarations selected "+m,eq(names,api.endpoints.filter(e=>e.module===m).map(e=>e.endpoint)));
   const a=td.APPLICATION_IMPORTED_AUDIT_INPUTS.find(r=>r.module===m),es=api.endpoints.filter(e=>e.module===m);
   ck("full per-file imported maps "+m,eq(a.endpoints,es.map(e=>e.endpoint))&&eq(a.explicit_arguments,es.map(e=>e.arity))&&eq(a.full_example_headers,es.map(e=>e.full_example_header))&&es.every((e,n)=>e.audit_example_ordinal===n));
 }
 ck("exact two multiple-endpoint modules",eq(fresh.filter(m=>api.endpoints.filter(e=>e.module===m).length===2),[fresh[7],fresh[9]])&&api.endpoints.every(e=>e.arity>0));
 for(const map of [ft.source_headers,ft.imported_example_headers,ft.result_types,ft.argument_orders,ft.argument_counts,ft.proof_delimiters,td.APPLICATION_PUBLIC_TYPES,td.APPLICATION_RESULT_TYPES,td.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,td.APPLICATION_AUDIT_DELIMITERS])ck("complete ordered24-key metadata map",eq(Object.keys(map),endpointNames));
 const topo=[],state={},edges=[];
 function visit(m){if(state[m]===1)throw Error("cycle "+m);if(state[m]===2)return;state[m]=1;for(const d of imports(sources[m])){if(d==="Std")continue;if(!sources[d])throw Error("missing source "+d);edges.push([m,d]);visit(d);}state[m]=2;topo.push(m);}
 for(const m of fresh)visit(m);
 ck("actual import-derived35-node51-edge DAG",topo.length===35&&edges.length===51&&eq(topo,dag.topological_order)&&eq(topo.filter(m=>freshSet.has(m)),fresh));
 ck("closure roots and explicit status",eq(dag.roots,fresh)&&dag.project_modules===35&&dag.project_edges===51&&eq(dag.standard_imports,["Std"])&&eq(dag.missing,[])&&eq(dag.cycles,[])&&dag.namespace_or_import_edits===0);
 ck("all35 source inventory positions",eq(si.rows.map(r=>r.module),topo)&&si.rows.every((r,n)=>r.topological_ordinal===n));
 for(const r of dag.rows)ck("DAG row and source graph "+r.module,r.source_git_blob===rows[r.module].git_blob&&r.role===rows[r.module].role&&eq(r.imports,imports(sources[r.module]))&&eq(td.APPLICATION_SOURCE_GRAPH[r.module],r.imports));
 ck("registry scope is only exact22 fresh modules",eq(registry.roots,fresh)&&eq(registry.modules,fresh)&&registry.id===x.project&&Object.keys(meta["Registry.json"]).length===1);
 ck("registry complete24 endpoints and owners",eq(registry.endpoints,endpointNames)&&eq(Object.keys(registry.endpoint_modules),endpointNames)&&api.endpoints.every(e=>registry.endpoint_modules[e.endpoint]===e.module));
 ck("target complete order and closure",td.APPLICATION_PROJECT===x.project&&eq(td.APPLICATION_MODULES,fresh)&&eq(td.APPLICATION_AUDITS,endpointNames)&&eq(td.APPLICATION_COMPILE_CLOSURE,topo));
 for(const [n,r] of td.APPLICATION_SOURCE_INPUTS.entries())ck("target source path and dependency map "+r.module,r.module===fresh[n]&&r.path===rows[r.module].checkpoint_path&&r.canonical_path===rows[r.module].canonical_path&&r.git_blob===gitBlob(sources[r.module])&&r.bytes===utf8(sources[r.module]).length&&eq(td.APPLICATION_FRESH_DEPENDENCIES[r.module],imports(sources[r.module])));
 ck("ten fresh and one inherited complete definitions",defs.fresh_public_definitions===10&&defs.inherited_explicit_support_definitions===1&&Object.keys(defs.definitions).length===11&&eq(defs.definitions,api.full_support_definitions));
 for(const [qualified,d] of Object.entries(defs.definitions)){
   const s=sources[d.module],pos=s.indexOf(d.full_definition),after=s.slice(pos+d.full_definition.length).trimStart();
   ck("complete literal support definition "+qualified,qualified===d.module+"."+d.name&&d.full_definition.startsWith("def "+d.name)&&d.full_definition.length>40&&pos===d.source_offset&&count(s,d.full_definition)===1&&gitBlob(s)===d.source_git_blob&&/^(?:private |theorem |def |#print|end |\/-)/.test(after));
 }
 const declaredDefinitions=fresh.flatMap(m=>[...sources[m].matchAll(/^def\s+(\S+)/gm)].map(a=>m+"."+a[1]));
 ck("all ten fresh public definitions retained",declaredDefinitions.length===10&&declaredDefinitions.every(k=>Object.hasOwn(defs.definitions,k)));
 const historical=JSON.parse(x.historical267_spec.raw);
 ck("exact held267 specification",gitBlob(x.historical267_spec.raw)==="ce23dbc0a38552249fb150dc6846a45df19d118b"&&x.historical267_spec.git_blob==="ce23dbc0a38552249fb150dc6846a45df19d118b");
 ck("separate eight historical acceptances",dep.previously_accepted.length===8&&eq(dep.previously_accepted.map(r=>r.module),expectedStatuses.filter(r=>r.status==="previously_accepted_prerequisite").map(r=>r.module)));
 for(const r of dep.previously_accepted){
   const old=r.module===historical.five_two.module?historical.five_two.source:historical.historical.all_sources[r.module];
   const key=r.module===historical.five_two.module?historical.five_two.key:historical.historical.accepted_module_keys[r.module];
   ck("historical source/key versus current-unbound "+r.module,old.git_blob===r.git_blob&&r.accepted_module_key===key&&/^[a-f0-9]{64}$/.test(key)&&r.current_object_admission===null&&r.current_product_receipt===null);
 }
 ck("separate five conditional exact-nine suppliers",dep.conditional_exact_nine.length===5&&eq(dep.conditional_exact_nine.map(r=>r.module),expectedStatuses.filter(r=>r.status.startsWith("conditional_")).map(r=>r.module)));
 for(const r of dep.conditional_exact_nine)ck("no conditional accepted key or admission "+r.module,r.accepted_module_key===null&&r.current_object_admission===null&&r.current_product_receipt===null&&r.role==="conditional_exact_nine_prerequisite");
 ck("conditional gate is not an acceptance",dep.conditional_gate.scope_modules===5&&dep.conditional_gate.full_endpoints===5&&dep.conditional_gate.explicit_arguments===53&&dep.conditional_gate.actual279_required===true&&dep.conditional_gate.success_observed_in_this_packet===false&&["accepted_keys","source_commit","base_commit","run_id","artifact","receipt"].every(k=>dep.conditional_gate[k]===null));
 const unbound={base_commit:null,source_commit:null,run_id:null,job_id:null,run_attempt:null,artifact:null,receipt:null,accepted_keys:null,ready:false};
 for(const [name,v] of Object.entries(meta))if(Object.hasOwn(v,"native"))ck("unbound native authority "+name,eq(v.native,unbound));
 ck("index and inert inventory authority unbound",eq(idx.runtime,unbound)&&eq(inventory.runtime,unbound));
 ck("custody-only accepted objects not discarded",dep.requirements.some(s=>s.includes("custody-only")&&s.includes("not a permission to discard"))&&dep.requirements.some(s=>s==="Do not compile or replay accepted dependencies."));
 ck("selected corrected d4e/c76 only",sources[fresh[5]]&&rows[fresh[5]].git_blob==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769"&&rows[fresh[11]].git_blob==="c76a1c50ce7429a4db18aac48aa4a74e439d9063"&&!si.rows.some(r=>["00b8a5a9717558a1328628f48ded922fe4ca86e8","67cd42b4b5ba947fed7fded149635c7bfdbd8b61"].includes(r.git_blob)));
 ck("new mirror7 successor excluded",fresh.filter(m=>m.includes("MirrorSeven")).length===2&&files["Notes.md"].includes("successor-profile work is excluded"));
 const mf=prov.families.find(f=>f.family==="mirror_forward"),m7=prov.families.find(f=>f.family==="mirror7");
 ck("authored mirror-forward proof boundary retained",mf.qualifications.some(s=>s.includes("Zero authored the original proof bodies"))&&mf.root_independent_source_review==="12c6f0a9bc193b37de503021748cccf6d9168f45");
 ck("no invented original mirror7 author inverse",m7.author_creation_inverse===null&&m7.qualifications.some(s=>s.includes("copying only")));
 ck("no source mutation or new research claim",prov.proof_changes===0&&prov.new_research===0&&prov.provider_requests===0&&prov.ref_mutations===0&&idx.source_and_audit_mutations===0);
 ck("seventy-four inert publication paths",idx.publication.length===73&&idx.complete_publication_count_including_this_index===74&&new Set(idx.publication.map(r=>r.path)).size===73&&idx.index_path===x.directory+"/Index.json");
 for(const r of idx.publication){if(pathBodies[r.path]!==undefined)ck("published exact assembly member "+r.name,sameIdentity(pathBodies[r.path],r)&&(r.readback===true||(r.kind==="unchanged_existing_blob"&&r.readback==="complete_literal_body_authenticated_from_held_immutable_packet")||(r.kind==="new_assembly_metadata"&&r.readback==="exact_remote_readback")));}
 ck("no host or workflow in cohort",inv.pairs.every(p=>!p.name.endsWith(".py")&&!p.name.endsWith(".yml")&&!p.name.endsWith(".yaml"))&&idx.publication.every(r=>!r.path.startsWith(".github/")));
 return {schema:"p196-fixed22-independent-inventory-checks-v1",status:"PASS_SOURCE_ONLY_INVENTORY",independent_checks:checks.length,checks,
  scope:{new_modules:22,full_endpoints:24,explicit_arguments:382,audit_files:22,source_dag_modules:35,project_edges:51,accepted_prerequisites:8,conditional_exact_nine_prerequisites:5,whole_pairs:68,unchanged_copies:57,metadata_creations:11,source_changes:0,audit_changes:0,source_reference_matches:32,audit_reference_matches:14,historical_namespace_correction_correspondences:1},
  full_endpoint_arities:argumentCounts,normalized_header_whitespace:originWhitespace,
  author_reproduction:{checks:1045,exact:true},
  authorship_disclosure:z.authorship_disclosure,
  qualifications:["Inventory and full-statement correspondence review only; no new independent mathematical proof review is claimed for authored sources.","The five exact-nine prerequisites remain conditional in this frozen packet. Later real acceptance must be supplied separately.","All native/base/provider fields remain unbound. The mathematical DAG does not replace future custody of the complete accepted parent.","No original mirror7 author inverse is synthesized; the68-pair inverse proves immutable copies and metadata creation."],
  operations:z.operations};
}
