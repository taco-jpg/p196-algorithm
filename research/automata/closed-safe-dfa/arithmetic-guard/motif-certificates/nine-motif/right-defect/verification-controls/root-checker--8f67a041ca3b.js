const author=function(INPUT){

function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}


function maskLean(raw){let a=raw.split(""),i=0,depth=0,str=false;while(i<raw.length){if(depth){if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";depth--;i+=2;}else{if(raw[i]!=="\n"&&raw[i]!=="\r")a[i]=" ";i++;}}else if(str){if(raw[i]==="\\"){i+=2;}else if(raw[i]==='"'){str=false;i++;}else i++;}else if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth=1;i+=2;}else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){a[i]=" ";i++;}}else if(raw[i]==='"'){str=true;i++;}else i++;}if(depth)throw Error("unclosed comment");return a.join("");}

function contractDeclarations(raw) {
 const mask=maskLean(raw);
 const re=/^(?:(?:@\[[^\]]*\])[ \t]*(?:\r?\n[ \t]*)?)*(?:(?:private|noncomputable|protected|unsafe|partial)\s+)*(?:theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm;
 const ms=[...mask.matchAll(re)];
 return ms.map((m,k)=>{
  let stop=k+1<ms.length?ms[k+1].index:mask.length;
  const tail=mask.slice(m.index,stop);
  const endCmd=tail.search(/^#(?:print|eval|check)|^end(?:\s|$)|^namespace\s|^open\s|^set_option\s|^attribute\s|^instance\b/gm);
  if(endCmd>=0)stop=m.index+endCmd;
  let end=stop;while(end>m.index&&/\s/.test(mask[end-1]))end--;
  let depth=0,headerEnd=-1;
  for(let j=m.index;j<end-1;j++){
   if("([{".includes(mask[j]))depth++;
   if(")]}".includes(mask[j]))depth--;
   if(depth===0&&(mask.slice(j,j+2)===":="||mask.slice(j,j+5)==="where")){headerEnd=j;break;}
   if(depth===0&&mask[j]==="\n"&&/^[ \t]*\|/.test(mask.slice(j+1))){headerEnd=j;break;}
  }
  if(headerEnd<0)throw Error("header delimiter: "+m[1]);
  while(headerEnd>m.index&&/\s/.test(raw[headerEnd-1]))headerEnd--;
  return {name:m[1],private:/\bprivate\s/.test(m[0]),source_start_utf16:m.index,source_end_utf16:end,full_header:raw.slice(m.index,headerEnd),full_declaration:raw.slice(m.index,end)};
 });
}

function typeFromHeader(h){const m=/^(?:theorem|def|abbrev)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*/.exec(h);if(!m)throw Error(h);let rest=h.slice(m[0].length),d=0,at=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))d++;if(")]}".includes(rest[i]))d--;if(d===0&&rest[i]===":"){at=i;break;}}if(at<0)throw Error("colon "+h);const b=rest.slice(0,at).trim(),t=rest.slice(at+1).trim();return b?"∀ "+b+",\n    "+t:t;}



const B=INPUT,A=B.API,R=[],ck=(n,v)=>R.push({name:n,ok:!!v}),S=A.whole_source_utf8,D=A.complete_public_type_driver,T=JSON.parse(B.providers_raw),X=JSON.parse(B.context_raw);
const checkDecl=(tag,r,s)=>{ck(tag+" extent",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(tag+" header",r.full_declaration.startsWith(r.full_header));ck(tag+" header hash",equal(textPin(r.full_header),r.header_identity));ck(tag+" body hash",equal(textPin(r.full_declaration),r.declaration_identity));ck(tag+" byte start",r.source_start_byte===textPin(s.slice(0,r.source_start_utf16)).bytes);ck(tag+" byte end",r.source_end_byte===textPin(s.slice(0,r.source_end_utf16)).bytes);};
ck("source",equal(textPin(S),A.subject.source));ck("driver",equal(textPin(D),A.subject.driver));ck("current162",equal(textPin(B.providers_raw),A.current_authority.providers));ck("current1078",equal(textPin(B.context_raw),A.current_authority.context));ck("fresh",!X.excluded_source_ids.includes(A.subject.source.git_blob)&&!T.providers.some(p=>equal(p.source,A.subject.source)));
const ds=contractDeclarations(S);ck("6 declarations",ds.length===6);ck("4 private",ds.filter(d=>d.private).length===4);
for(const r of B.declarations.declarations){checkDecl("own "+r.index,r,S);ck("own source "+r.index,equal(r.source,A.subject.source));ck("own parser "+r.index,ds[r.index].full_declaration===r.full_declaration);}
for(const t of B.types.types){const r=B.declarations.declarations.find(r=>r.qualified_name===t.qualified_name);ck("public "+t.index,!r.private);ck("type header "+t.index,r.full_header===t.full_source_header);ck("type full "+t.index,typeFromHeader(r.full_header)===t.full_public_type);ck("type pin "+t.index,equal(textPin(t.full_public_type),t.type_identity));ck("example "+t.index,D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);ck("example pin "+t.index,equal(textPin(t.full_imported_example),t.example_identity));ck("example name "+t.index,t.full_imported_example.includes(t.qualified_name));}
const aud=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);ck("ordered2 audits",aud(S).length===2&&equal(aud(S),aud(D))&&equal(aud(S),A.ordered_audits));

for(const n of B.closure.nodes){ck("node "+n.module,equal(textPin(n.full_source_utf8),n.source));ck("imports "+n.module,equal([...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),n.imports));if(n.module===A.subject.module){ck("own pending",n.object===null&&n.qualification===null);continue;}const q=n.qualification,p=T.providers[q.path[1]];ck("provider module "+n.module,p.module===n.module);ck("provider source "+n.module,equal(p.source,n.source));ck("provider object "+n.module,equal(p.object,n.object));ck("full scope "+n.module,equal(q.complete_original_scope,p));ck("authority "+n.module,equal(q.authority,A.current_authority.providers));}
for(const e of B.closure.edges){const i=B.closure.nodes.findIndex(n=>n.module===e.from),j=B.closure.nodes.findIndex(n=>n.module===e.to);ck("DAG "+e.from+" "+e.to,j>=0&&i>j);}
ck("25 nodes24 qualified",B.closure.nodes.length===25&&B.closure.counts.qualified_imported===24&&B.closure.counts.pending_imported===0);
for(const r of B.contracts.contracts){const o=B.contracts.whole_sources.find(s=>s.module===r.module),q=r.current_qualification,p=T.providers[q.path[1]];checkDecl("contract "+r.index,r,o.full_source_utf8);ck("contract public "+r.index,!r.private);ck("contract owner "+r.index,equal(textPin(o.full_source_utf8),r.source));ck("contract scope "+r.index,p.module===r.module&&equal(q.complete_original_scope,p)&&equal(p.source,r.source));}
for(const r of B.SDK.contracts){const o=B.SDK.whole_sources.find(s=>s.module===r.module);checkDecl("SDK "+r.index,r,o.full_source_utf8);ck("SDK source "+r.index,equal(textPin(o.full_source_utf8),r.source));ck("SDK official "+r.index,r.official_url.includes("leanprover/lean4")&&r.official_url.includes("v4.19.0"));}
ck("whole addition",B.addition.after.whole_source_utf8===S&&B.addition.after.whole_driver_utf8===D);ck("whole packet",B.packet.whole_source_utf8===S&&B.packet.whole_driver_utf8===D);
ck("local actual output",ds.find(d=>d.name==="nine_preserving_edge_nonzero_defect").full_header.includes("hOutput : e.outMotif = [9]"));ck("positive full return",ds.find(d=>d.name==="returned_singleton_nine_phase_constraint").full_header.includes("hp : 0 < p")&&ds.find(d=>d.name==="returned_singleton_nine_phase_constraint").full_header.includes("hReturn : f p = f 0"));
ck("original terminal",S.includes("zero_edge_short_suffix e hnonempty hzero")&&S.includes("Terminal e.port none")&&S.includes("Terminal e.port (some v)")&&S.includes("have heven : v % 2 = 0"));ck("no forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(maskLean(S)));
return {schema:"P196_SINGLETON_NINE_RIGHT_DEFECT_STATIC_CHECKS_V1",status:R.every(r=>r.ok)?"PASS":"FINDINGS",comparisons:R.length,findings:R.filter(r=>!r.ok),records:R,execution:{compiler_invocations:0,native_invocations:0,grid_invocations:0}};

};
function reviewNineRightRoot(I,A,S,D,providers,H){
 const r=author(I),base=r.comparisons,ck=(name,v)=>r.records.push({name:"ROOT "+name,ok:!!v}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 eq("final API preserves complete reviewed packet",Object.fromEntries(Object.entries(A).filter(([k])=>k!=="static_checks")),I.API);
 eq("whole source literal",A.whole_source_utf8,S);eq("whole driver literal",A.complete_public_type_driver,D);
 eq("own module",A.subject.module,"P196.OriginalMotifNineRightDefect");
 eq("counts",[A.counts.own_declarations,A.counts.private_declarations,A.counts.public_types,A.counts.ordered_audits,A.counts.qualified_providers,A.counts.pending_parents],[6,4,2,2,24,0]);
 const names=["P196.OriginalMotifNineRightDefect.nine_preserving_edge_nonzero_defect","P196.OriginalMotifNineRightDefect.returned_singleton_nine_phase_constraint"];
 eq("exact public names",A.public_type_order,names);eq("all original audits",A.ordered_audits,names);eq("same source audits",A.source_ordered_audits,names);
 eq("local endpoint complete header",A.public_types[0].full_source_header,"theorem nine_preserving_edge_nonzero_defect {a b : Frame}\n    (e : MotifEdge a b)\n    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9]) :\n    centralDefect a ≠ 0");
 eq("returned endpoint complete header",A.public_types[1].full_source_header,"theorem returned_singleton_nine_phase_constraint\n    (p : Nat) (hp : 0 < p) (f : Nat → Frame)\n    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))\n    (hReturn : f p = f 0) (hInitial : (f 0).motif = [9]) :\n    (∀ j, j ≤ p → (f j).motif = [9]) ∧\n      ∀ j, j ≤ p → centralDefect (f j) ≠ 0");
 eq("literal authority",I.providers_raw,JSON.stringify(JSON.parse(I.providers_raw),null,2)+"\n");
 const P=providers.providers;eq("current authority size",P.length,162);
 for(const n of I.closure.nodes){
  eq("whole closure source "+n.module,H.textPin(n.full_source_utf8),n.source);
  if(n.module===A.subject.module){eq("own source-only",n.status,"SOURCE_ONLY_UNCOMPILED");continue;}
  const p=P.find(x=>x.module===n.module);ck("qualified supplier exists "+n.module,!!p);if(!p)continue;
  eq("full qualified supplier scope "+n.module,n.qualification.complete_original_scope,p);
  eq("supplier source "+n.module,n.source,p.source);eq("supplier object "+n.module,n.object,p.object);
 }
 const ds=I.declarations.declarations,body=n=>ds.find(x=>x.name===n)?.full_declaration||"";
 ck("closed singleton loop uses complete PairPath",body("singleton_loop_data").includes("PairPath s [q] ys s"));
 ck("complementary carry derived from original mass identity",body("singleton_nine_loop_carries").includes("transition_mass_balance hstep")&&body("singleton_nine_loop_carries").includes("s.low + s.high = 1"));
 const local=body("nine_preserving_edge_nonzero_defect");
 ck("normalization explicitly requires zero defect and nonempty motif",local.includes("zero_edge_short_suffix e hnonempty hzero"));
 ck("empty residual follows singleton length",local.includes("have hlength : R0.length = 0")&&local.includes("have hnil : R0 = []"));
 ck("original terminal transported to same full port",local.includes("rw [hfinish] at hterminal")&&local.includes("Terminal e.port none")&&local.includes("Terminal e.port (some v)"));
 ck("true-center parity preserved",local.includes("have heven : v % 2 = 0 := ht.2.2.1"));
 const pred=body("singleton_nine_predecessor");
 ck("backward nine follows bounded original charge",pred.includes("motif_edge_charge e")&&pred.includes("have hbound : c ≤ 2")&&pred.includes("have hvalue : q = 9 := by omega"));
 const cycle=body("returned_singleton_nine_phase_constraint");
 ck("same complete return used for backward induction",cycle.includes("hback")&&cycle.includes("hReturn")&&cycle.includes("singleton_nine_predecessor (e j hj) hnext"));
 ck("output identified only by qualified rigid-left theorem",cycle.includes("returning_cycle_rigid_left p f e hReturn j hj")&&cycle.includes("nine_preserving_edge_nonzero_defect (e j hj)"));
 ck("last phase uses literal return and positive period",cycle.includes("rw [heq, hReturn]")&&cycle.includes("exact hnonzero 0 hp"));
 ck("public conclusions are necessary constraints only",A.public_types.every(t=>!t.full_public_type.includes("∃")&&!t.full_public_type.includes("False")));
 r.schema="P196_SINGLETON_NINE_RIGHT_DEFECT_ROOT_CHECKS_V1";r.comparisons=r.records.length;r.independent_root_checks=r.comparisons-base;r.findings=r.records.filter(x=>!x.ok);r.status=r.findings.length?"FINDINGS":"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE";return r;
}
