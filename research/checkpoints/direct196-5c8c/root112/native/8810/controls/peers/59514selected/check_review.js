/* Pure source/identity reviewer. No Lean or accepted proof execution. */
const H=eval("(() => {\n const utf8=s=>{const out=[];for(const c of s){const x=c.codePointAt(0);if(x<128)out.push(x);else if(x<2048)out.push(192|(x>>6),128|(x&63));else if(x<65536)out.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else out.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return Uint8Array.from(out);};\n const hex=x=>(x>>>0).toString(16).padStart(8,\"0\");\n function padded(b){const n=Math.ceil((b.length+9)/64)*64,p=new Uint8Array(n);p.set(b);p[b.length]=128;let bits=BigInt(b.length)*8n;for(let i=0;i<8;i++){p[n-1-i]=Number(bits&255n);bits>>=8n;}return p;}\n const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));\n function sha1(b){const p=padded(b),w=new Uint32Array(80);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}let t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return h.map(hex).join(\"\");}\n function sha256(b){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padded(b),w=new Uint32Array(64);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}let[a,b,c,d,e,f,g,j]=h;for(let i=0;i<64;i++){const t1=(j+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+k[i]+w[i])>>>0,t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;j=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0,(h[5]+f)>>>0,(h[6]+g)>>>0,(h[7]+j)>>>0];}return h.map(hex).join(\"\");}\n function dig(s){const b=utf8(s),head=utf8(\"blob \"+b.length+\"\\0\"),g=new Uint8Array(head.length+b.length);g.set(head);g.set(b,head.length);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(g)};}\n return {utf8,sha1,sha256,dig};\n})()");
const checkSelected108=function checkSelected108(I,H){
 const checks=[]; const add=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence});
 const canon=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const same=(a,b)=>canon(a)===canon(b);
 const imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm),m=>m[1]);
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|lemma|def) "+n+"(?:\\s|:)","m").exec(s);if(!m)return null;const z=s.slice(m.index),end=/\n(?=(?:private )?(?:theorem|lemma|def) |end(?:\s|\n)|#print|open Lean in|macro )/.exec(z);return (end?z.slice(0,end.index):z).trimEnd();};
 const header=(s,n)=>{const d=decl(s,n);return d?d.slice(0,d.indexOf(":= by")).trimEnd():null;};
 const body=(s,n)=>{const d=decl(s,n);return d?d.slice(d.indexOf(": Prop :=")+": Prop :=".length).replace(/^\n/,""):null;};
 const names=(s,k)=>Array.from(s.matchAll(new RegExp("^"+k+" ([A-Za-z0-9_]+)","gm")),m=>m[1]);
 const S=I.candidate.source,A=I.candidate.audit,P=JSON.parse(I.candidate.plan),E=I.expected,C=JSON.parse(I.candidate.public_contracts),B=JSON.parse(I.inherited.base_plan);
 for(const [k,v] of [["source",S],["audit",A],["plan",I.candidate.plan]])add("candidate."+k+".identity",H.dig(v).git_blob===E[k],H.dig(v));
 add("plan.source.pin",same(H.dig(S),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,P.target.source[k]]))),P.target.source);
 add("plan.audit.pin",same(H.dig(A),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,P.target.audit[k]]))),P.target.audit);
 add("source.imports",same(imports(S),P.target.imports),imports(S));
 add("audit.import",same(imports(A),[E.module]),imports(A));
 add("module.target",P.target.module===E.module,P.target.module);
 add("namespace.source",S.includes("namespace "+E.namespace+"\n")&&S.endsWith("end "+E.namespace+"\n"),E.namespace);
 add("namespace.audit",A.includes("namespace "+E.namespace+"\n")&&A.endsWith("end "+E.namespace+"\n"),E.namespace);
 for(const [k,v] of [["autoImplicit","false"],["Elab.async","false"],["maxHeartbeats","1000000"]]){
  add("source.option."+k,S.includes("set_option "+k+" "+v),v);
  add("audit.option."+k,A.includes("set_option "+k+" "+v),v);
 }
 add("source.no.admission",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b/.test(strip(S)),true);
 add("source.no.new.axiom",!/^axiom /m.test(S),true);
 add("public.theorem.names",same(names(S,"theorem"),E.theorems),names(S,"theorem"));
 add("public.definition.names",same(names(S,"def"),[E.predicate]),names(S,"def"));
 for(const n of E.theorems){
  const expected="theorem "+n+C.full_public_headers[n],actual=header(S,n);
  add("full.type."+n,actual===expected,actual);
  add("full.audit."+n,A.includes("example"+C.full_public_headers[n]+" :=\n  "+n),C.full_public_headers[n]);
  add("source.print."+n,S.includes("#print axioms "+E.namespace+"."+n),n);
  add("audit.print."+n,A.includes("#print axioms "+E.namespace+"."+n),n);
 }
 const pred=body(S,E.predicate);
 add("predicate.complete.author.body",pred===C.complete_predicate_body,pred);
 add("predicate.audit.signature",A.includes("#check ("+E.predicate+" : Nat → Nat → (Nat → Nat) → Prop)"),E.predicate);
 add("predicate.audit.body",A.includes(E.predicate+" t n d = (\n"+pred+") := rfl"),pred);
 add("predicate.source.print",S.includes("#print axioms "+E.namespace+"."+E.predicate),E.predicate);
 add("predicate.audit.print",A.includes("#print axioms "+E.namespace+"."+E.predicate),E.predicate);
 add("plan.full.type.count",P.target.full_theorem_assertions===E.theorems.length,P.target.full_theorem_assertions);
 add("plan.predicate.count",P.target.definition_signatures===1&&P.target.definition_body_assertions===1,[P.target.definition_signatures,P.target.definition_body_assertions]);
 add("plan.endpoints",same(P.target.axiom_endpoints,[...E.theorems,E.predicate].map(n=>E.namespace+"."+n)),P.target.axiom_endpoints);
 add("plan.accepted124",Object.keys(P.accepted_providers).length===124&&P.accepted_provider_count===124,124);
 add("plan.pending.count",Object.keys(P.pending_providers).length===E.pendingCount&&P.pending_provider_count===E.pendingCount,E.pendingCount);
 add("plan.graph.count",Object.keys(P.graph).length===E.nodeCount&&P.node_count===E.nodeCount,E.nodeCount);
 add("plan.predecessor.count",P.total_predecessors===E.nodeCount-1,P.total_predecessors);
 add("plan.standard.roots",same(P.standard_runtime_roots,["Lean","Std"]),P.standard_runtime_roots);
 const oldRows=B.providers||B.accepted_providers;
 add("old124.provider.names",same(Object.keys(P.accepted_providers).sort(),Object.keys(oldRows).sort()),Object.keys(oldRows).length);
 for(const [mod,row]of Object.entries(P.accepted_providers)){
  add("old124.literal."+mod,same(row,oldRows[mod]),{module:mod,source:row.source.git_blob,object:row.object.git_blob,authority:row.authority});
  add("graph.accepted.imports."+mod,same(P.graph[mod],row.imports),row.imports);
 }
 const nodes={...P.accepted_providers,...P.pending_providers,[E.module]:P.target},index=new Map(P.topological_order.map((n,i)=>[n,i]));
 add("graph.node.inventory",same(Object.keys(P.graph).sort(),Object.keys(nodes).sort()),Object.keys(nodes).length);
 add("graph.topological.inventory",same([...index.keys()].sort(),Object.keys(nodes).sort())&&index.size===P.topological_order.length,index.size);
 const badEdges=[],external=new Set();
 for(const [m,ds]of Object.entries(P.graph))for(const d of ds){if(d.startsWith("P196.")){if(!(d in nodes)||!(index.get(d)<index.get(m)))badEdges.push([m,d]);}else external.add(d.split(".")[0]);}
 add("graph.topological.edges",badEdges.length===0,badEdges);
 add("graph.external.roots",same([...external].sort(),["Lean","Std"]),[...external].sort());
 const seen=new Set();const visit=m=>{if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))visit(d);};visit(E.module);
 add("graph.minimal.reachable",seen.size===E.nodeCount&&Object.keys(nodes).every(m=>seen.has(m)),seen.size);
 for(const [mod,s]of Object.entries(I.suppliers)){
  const row=P.accepted_providers[mod],pin=H.dig(s);
  add("supplier.complete.identity."+mod,!!row&&["bytes","sha256","git_blob"].every(k=>pin[k]===row.source[k]),pin);
  add("supplier.actual.imports."+mod,same(imports(s),row.imports),imports(s));
  const req=E.supplierDecls[mod];
  add("supplier.namespace."+mod,s.includes("namespace "+req.namespace+"\n"),req.namespace);
  for(const n of req.private)add("supplier.private."+mod+"."+n,!!decl(s,n)&&new RegExp("^private (?:def|theorem|lemma) "+n+"(?:\\s|:)","m").test(s),decl(s,n));
  for(const n of req.public)add("supplier.public."+mod+"."+n,!!decl(s,n)&&new RegExp("^(?:def|theorem|lemma) "+n+"(?:\\s|:)","m").test(s),decl(s,n));
 }
 for(const [m,r]of Object.entries(I.pending)){
  const row=P.pending_providers[m];
  for(const key of ["source","audit"]){const pin=H.dig(r[key]);add("pending."+key+".identity."+m,!!row&&["bytes","sha256","git_blob"].every(k=>pin[k]===row[key][k]),pin);}
  add("pending.actual.imports."+m,same(imports(r.source),row.imports),imports(r.source));
  add("pending.graph.imports."+m,same(P.graph[m],row.imports),row.imports);
 }
 add("target.graph.imports",same(P.graph[E.module],imports(S)),P.graph[E.module]);
 const parentPins=P.parent_plans||(P.parent_plan?[P.parent_plan]:[]);
 add("parent.plan.count",parentPins.length===I.parent_plans.length,parentPins.length);
 for(let i=0;i<parentPins.length;i++){
  const pin=H.dig(I.parent_plans[i]);add("parent.plan.identity."+i,["bytes","sha256","git_blob"].every(k=>pin[k]===parentPins[i][k]),pin);
  const pp=JSON.parse(I.parent_plans[i]);add("parent.plan.old124."+i,same(pp.accepted_providers||pp.providers,P.accepted_providers),124);
 }
 const pm=JSON.parse(I.inherited.base_peer.map);
 add("inherited.peer.map.identity",H.dig(I.inherited.base_peer.map).git_blob==="96693022a141480f0c3f796cb0ec3381e37071a5",H.dig(I.inherited.base_peer.map));
 add("inherited.peer.result",pm.passed===961&&pm.failed===0&&pm.assessment_count===24&&pm.native_actions===0,{passed:pm.passed,failed:pm.failed,assessments:pm.assessment_count});
 for(const r of pm.files){const text=I.inherited.base_peer.files[r.relative_path],pin=typeof text==="string"?H.dig(text):null;add("inherited.peer.payload."+r.relative_path,!!pin&&["bytes","sha256","git_blob"].every(k=>pin[k]===r[k]),pin);}
 const aliasActual=Array.from(S.matchAll(/macro "([^"]+)" : term => pure \(mkIdent \(mkPrivateNameCore\n  `([A-Za-z0-9_.]+)\n  `([A-Za-z0-9_.]+)\)\)/g),m=>({alias:m[1],module:m[2],name:m[3]}));
 add("aliases.count",aliasActual.length===Object.keys(E.aliases).length,aliasActual);
 for(const [a,n]of Object.entries(E.aliases))add("alias.exact."+a,aliasActual.some(r=>r.alias===a&&r.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn"&&r.name==="Direct196Overflow.BTenEighteenZeroNineReturn."+n),n);
 add("accepted.helper.proofs.not.copied",Object.entries(I.suppliers).every(([m,s])=>[...E.supplierDecls[m].private,...E.supplierDecls[m].public].every(n=>!S.includes(decl(s,n)))),true);
 if(I.case==="12412selected"){
  add("entry.ownwidth5.only",Object.values(C.full_public_headers).every(h=>h.includes("(room : 5≤n) (fbit : f<2)")&&!/\(.*(?:clock|time)/.test(h)),true);
  add("same.predecessor.one.selection",(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1&&!S.includes("previous_columns"),true);
  add("four.typed.projections",[0,1,2,3].every(i=>S.includes("have d"+i+" : columnSum d n "+i+"=")),4);
  for(const [i,y] of [[0,"12"],[1,"4"],[2,"12"],[3,"(6+9*f)"]])add("cell.same.original."+i,S.includes("twelveFourTwelveCell q R "+i+" 0 0 "+y+" ad"),{index:i,output:y,lo:0,hi:0});
  add("both.f.bit.cases",S.includes("rcases (show f=0 ∨ f=1 by omega) with rfl | rfl"),true);
  add("f0.only.6263.exclude",S.includes("actual_six_two_six_three_impossible\n      (t-1) R r roomR canR source"),true);
  add("f1.same.complete.6267",S.includes("previous_six_two_six_seven (t-1) R r roomR canR source")&&pred.endsWith("SixTwoSixSevenEarlierAt (t-1) R r"),true);
  add("parent.6267.guard",header(I.pending["P196.Direct196Overflow.BSixTwoSixSevenReturn"].source,"previous_six_two_six_seven").includes("(room : 5≤n)"),5);
  add("parent.6267.bound.fields",body(I.pending["P196.Direct196Overflow.BSixTwoSixSevenReturn"].source,"SixTwoSixSevenEarlierAt").includes("10≤n ∧ 6≤t"),true);
  add("closed.clock.lemma",S.includes("private theorem lift_six_pred_clock (t : Nat) (h : 6≤t-1) : 7≤t := by omega"),true);
  add("complete.map.current.width",pred.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),true);
  add("all.ports",pred.includes("carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1"),true);
  add("all.cuts",Array.from({length:4},(_,j)=>j+1).every(i=>pred.includes("actualState R (columnSum r R) "+i+"=")),4);
  add("whole.trace",pred.includes("NoOverflow [12,4,12,15] (wordPrefix (columnSum r R) 4) 0 0"),true);
  const rp=P.pending_providers["P196.Direct196Overflow.BSixTwoOneObstruction"].source_repair_join;
  add("621.normalization.record",H.dig(I.selected_621_repair).git_blob===rp.repair_record.git_blob,H.dig(I.selected_621_repair));
  add("621.frozen.pending.qualification",rp.native_status==="PENDING_NOT_ACCEPTED"&&P.qualification.includes("original6263 c3 plan remains frozen"),P.qualification);
 }else{
  const parent=I.pending["P196.Direct196Overflow.BFiveNineFiveFourteenReturn"].source,oldBody=body(parent,"FiveNineFiveFourteenEarlierAt");
  const inverse=pred.replace("    (Canonical","    Canonical").replace(/0 0\) ∧ a=1$/,"0 0");
  add("entire.parent.predicate.inverse",inverse===oldBody,{old_body:oldBody,inverse_body:inverse});
  add("actual291216.no.width.clock.guard",!C.full_public_headers.actual_two_nine_twelve_sixteen_impossible.includes("room")&&!C.full_public_headers.actual_two_nine_twelve_sixteen_impossible.includes("clock"),C.full_public_headers.actual_two_nine_twelve_sixteen_impossible);
  add("new.family.no.width.clock.guard",!C.full_public_headers.previous_five_nine_five_fourteen_selected.includes("room")&&!C.full_public_headers.previous_five_nine_five_fourteen_selected.includes("clock"),true);
  add("derived.room.from.triple",S.includes("twoNineTwelveRoomFive t n 2 9 12 d can current3 (by decide) (by decide)"),true);
  add("same.NG.row.selection",S.includes("actual_nongrowing_four_relation t n 2 9 12 16 d room can head")&&(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1,true);
  add("growth.balance.first",S.includes("growing_source_balance 2 7 1 A a b"),[2,7,1]);
  add("growth.balance.second",S.includes("growing_source_balance 7 5 a B b f"),[7,5]);
  add("growth.output.bound",S.includes("growing_output_bounds 5 b 16 C f bbit fbit reverse2 emission3"),[5,16]);
  add("growth.far.bit.preserved",S.includes("fbit,reverse2,emission3")&&S.includes("Bbound bbit fbit reverse1 emission2 reverse2"),true);
  add("reuse.exact.2912NG",S.includes("two_nine_twelve_nongrowing_source _ trace"),true);
  add("reuse.exact.actual1416",S.includes("actual_one_four_sixteen_impossible (t-1) R r")&&S.includes("actual_width_four_positive (t-1) R r (by omega) canR"),true);
  const refinement=decl(S,"refine_five_nine_five_fourteen_history");
  add("refinement.same.witness",refinement.includes("obtain ⟨can,head,room,clock,r,R,a,body⟩ := history")&&refinement.includes("have kept := body")&&refinement.includes("⟨can,head,room,clock,r,R,a,kept,selected⟩"),true);
  add("refinement.no.reselection",!refinement.includes("previous_columns")&&!refinement.includes("actual_nongrowing_four_relation")&&!refinement.includes("previous_five_nine_five_fourteen t"),true);
  add("refinement.original.bitbound",refinement.includes("_zero,abit,source,_rest"),true);
  add("refinement.excludes.only.a0",refinement.includes("by_cases zero : a=0")&&refinement.includes("actual_two_nine_twelve_sixteen_impossible (t-1) R r canR bad"),true);
  add("public.wrapper.once",(decl(S,"previous_five_nine_five_fourteen_selected").match(/previous_five_nine_five_fourteen t n d can head/g)||[]).length===1,true);
  add("old.prefix.field.retained",pred.includes("[2,9+5*a,12,16-10*a]"),true);
  add("parent.pending.qualification",P.pending_provider_count===1&&P.qualification.includes("Only the new59514 return is pending"),P.qualification);
 }
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.executed-source-review-checks.v1",case:I.case,passed:checks.length-failed.length,failed:failed.length,checks,native_actions:0,accepted_proof_replays:0,original_transition_queries:0};
};
if (typeof require !== 'undefined' && require.main === module) {
  const fs=require('fs');
  const input=JSON.parse(fs.readFileSync(process.argv[2]||'review_inputs.json','utf8'));
  const result=checkSelected108(input,H);
  fs.writeFileSync(process.argv[3]||'checks.json',JSON.stringify(result,null,2)+'\n');
  process.stdout.write(JSON.stringify({passed:result.passed,failed:result.failed})+'\n');
  process.exitCode=result.failed?1:0;
}
