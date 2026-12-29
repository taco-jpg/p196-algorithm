/* Pure source/API/identity review; no native commands. */
const H=eval("(() => {\n const utf8=s=>{const out=[];for(const c of s){const x=c.codePointAt(0);if(x<128)out.push(x);else if(x<2048)out.push(192|(x>>6),128|(x&63));else if(x<65536)out.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else out.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return Uint8Array.from(out);};\n const hex=x=>(x>>>0).toString(16).padStart(8,\"0\");\n function padded(b){const n=Math.ceil((b.length+9)/64)*64,p=new Uint8Array(n);p.set(b);p[b.length]=128;let bits=BigInt(b.length)*8n;for(let i=0;i<8;i++){p[n-1-i]=Number(bits&255n);bits>>=8n;}return p;}\n const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));\n function sha1(b){const p=padded(b),w=new Uint32Array(80);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}let t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return h.map(hex).join(\"\");}\n function sha256(b){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padded(b),w=new Uint32Array(64);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let o=0;o<p.length;o+=64){for(let i=0;i<16;i++)w[i]=(p[o+4*i]<<24)|(p[o+4*i+1]<<16)|(p[o+4*i+2]<<8)|p[o+4*i+3];for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}let[a,b,c,d,e,f,g,j]=h;for(let i=0;i<64;i++){const t1=(j+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+k[i]+w[i])>>>0,t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;j=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0,(h[5]+f)>>>0,(h[6]+g)>>>0,(h[7]+j)>>>0];}return h.map(hex).join(\"\");}\n function dig(s){const b=utf8(s),head=utf8(\"blob \"+b.length+\"\\0\"),g=new Uint8Array(head.length+b.length);g.set(head);g.set(b,head.length);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(g)};}\n return {utf8,sha1,sha256,dig};\n})()");
const check1242=function check1242(I,H){
 const checks=[];const add=(label,passed,details)=>checks.push({label,passed:!!passed,details});
 const canon=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const same=(x,y)=>canon(x)===canon(y),pinOk=(text,p)=>{const h=H.dig(text);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const im=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm),m=>m[1]);
 const decl=(s,n)=>{const r=new RegExp("^(?:private )?(?:theorem|def) "+n+"(?:\\s|:)","m").exec(s);if(!r)return null;const z=s.slice(r.index),e=/\n(?=(?:private )?(?:theorem|def) |#print|end(?:\s|\n)|open Lean in)/.exec(z);return(e?z.slice(0,e.index):z).trimEnd();};
 const S=I.candidate.source,A=I.candidate.audit,P=JSON.parse(I.candidate.plan),B=JSON.parse(I.base_plan),C=JSON.parse(I.candidate.contracts),rows=P.providers;
 const module="P196.Direct196Overflow.BTwelveFourTwoObstruction",ns="Direct196Overflow.BTwelveFourTwoObstruction",theorem="actual_twelve_four_two_impossible";
 for(const [k,h]of [["source","474571e2bfd8f6bd14b962d79bafd75a857a1533"],["audit","aae3d89586b72410feeec21e691a37c9aa4aa34f"],["plan","325b16e6d63fa848f6ca333eee223c05c7e2191c"]])add("candidate."+k,H.dig(I.candidate[k]).git_blob===h,H.dig(I.candidate[k]));
 add("target.source.pin",pinOk(S,P.target.source),P.target.source);
 add("target.audit.pin",pinOk(A,P.target.audit),P.target.audit);
 add("source.imports",same(im(S),["Lean","P196.Direct196Overflow.BSixTwoOneObstruction"])&&same(im(S),P.target.imports),im(S));
 add("audit.import",same(im(A),[module]),im(A));
 add("public.theorem.inventory",same(Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),[theorem]),theorem);
 add("no.definition",!/^def /m.test(S),true);
 const header=decl(S,theorem).split(" := by")[0].replace("theorem "+theorem,"");
 add("public.full.type",header===C.full_public_type,header);
 const am=/^example([\s\S]*?) :=/m.exec(A);
 add("audit.full.type",!!am&&am[1].replace(/\s+/g,"")===header.replace(/\s+/g,""),am?am[1]:null);
 add("audit.exact.application",A.includes("BTwelveFourTwoObstruction.actual_twelve_four_two_impossible t n d can head"),true);
 add("audit.namespace.open",A.includes("open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization"),true);
 add("public.no.room.clock.fourth",C.public_extra_width_premises===0&&C.public_extra_time_premises===0&&!/room|clock|\(f|fourth/.test(header),header);
 add("source.audit.print",S.includes("#print axioms "+ns+"."+theorem)&&A.includes("#print axioms "+ns+"."+theorem),theorem);
 add("no.admission",!/\b(sorry|admit|native_decide|by_contra|unsafe)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")),true);
 for(const [k,v]of [["autoImplicit","false"],["Elab.async","false"],["maxHeartbeats","1000000"]])add("source.option."+k,S.includes("set_option "+k+" "+v),v);
 add("audit.autoImplicit",A.includes("set_option autoImplicit false"),true);
 add("plan.target.scope",P.target.module===module&&P.target.full_theorem_assertions===1&&P.target.definition_signatures===0&&P.target.definition_body_assertions===0&&same(P.target.axiom_endpoints,[ns+"."+theorem]),P.target);
 add("plan125.126",Object.keys(rows).length===125&&P.accepted_provider_count===125&&P.pending_provider_count===0&&P.node_count===126,125);
 add("old124.plan.pin",pinOk(I.base_plan,P.old124_plan),P.old124_plan);
 const old=B.providers||B.accepted_providers;
 add("old124.count",Object.keys(old).length===124,124);
 for(const [m,r]of Object.entries(old)){
  add("old124.whole.row."+m,same(rows[m],r),{source:r.source.git_blob,object:r.object.git_blob,authority:r.authority});
  add("old124.graph.imports."+m,same(P.graph[m],r.imports),r.imports);
 }
 const newname="P196.Direct196Overflow.BSixTwoOneObstruction",newrow=rows[newname];
 add("only.new621",same(Object.keys(rows).filter(m=>!(m in old)),[newname]),newname);
 const nodes={...rows,[module]:P.target},index=new Map(P.topological_order.map((n,i)=>[n,i]));
 add("graph.inventory",same(Object.keys(P.graph).sort(),Object.keys(nodes).sort())&&same([...index.keys()].sort(),Object.keys(nodes).sort())&&P.topological_order.length===126,126);
 const bad=[],ext=new Set();for(const [m,ds]of Object.entries(P.graph))for(const d of ds){if(d.startsWith("P196.")){if(!(d in nodes)||!(index.get(d)<index.get(m)))bad.push([m,d]);}else ext.add(d.split(".")[0]);}
 add("graph.edges",bad.length===0,bad);
 add("graph.standard.roots",same([...ext].sort(),["Lean","Std"])&&same(P.standard_runtime_roots,["Lean","Std"]),[...ext].sort());
 const seen=new Set();const walk=m=>{if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]||[])if(d.startsWith("P196."))walk(d);};walk(module);
 add("graph.minimal",seen.size===126&&Object.keys(nodes).every(m=>seen.has(m)),seen.size);
 for(const [m,s]of Object.entries(I.suppliers)){add("used.source."+m,pinOk(s,rows[m].source),H.dig(s));add("used.imports."+m,same(im(s),rows[m].imports),im(s));}
 const ten=I.suppliers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
 for(const [macro,name]of Object.entries({twelveFourTwoCell:"ng_cell",twelveFourTwoInverse:"ng_old_inverse",twelveFourTwoRoomFive:"actual_room_five_of_three",twelveFourTwoPrefixFour:"prefix_three_four"})){
  const exact='macro "'+macro+'" : term => pure (mkIdent (mkPrivateNameCore\n  `P196.Direct196Overflow.BTenEighteenZeroNineReturn\n  `Direct196Overflow.BTenEighteenZeroNineReturn.'+name+'))';
  add("private.alias."+macro,S.includes(exact)&&new RegExp("^private theorem "+name+"(?:\\s|:)","m").test(ten),decl(ten,name));
 }
 add("private.alias.count",(S.match(/macro "/g)||[]).length===4,4);
 add("accepted.helpers.not.copied",["ng_cell","ng_old_inverse","actual_room_five_of_three","prefix_three_four"].every(n=>!S.includes(decl(ten,n))),true);
 add("prefix.public",/^theorem prefix_three/m.test(I.suppliers["P196.Actual196FourteenSourceNineReturnSlice01"]),true);
 add("mode.public",/^theorem mode_twelve_four/m.test(I.suppliers["P196.Actual196FourteenSourceEighteenZeroReturnSourceForms"]),true);
 add("predecessor.public",/^theorem actual_nongrowing_four_relation/m.test(I.suppliers["P196.Actual196FourteenSourceEighteenZeroReturnStructure"]),true);
 add("derived.room.same.head",S.includes("twelveFourTwoRoomFive t n 12 4 2 d can head (by decide) (by decide)"),true);
 add("fourth.free.actual",S.includes("twelveFourTwoPrefixFour (columnSum d n) 12 4 2 head")&&S.includes("actual_nongrowing_four_relation t n 12 4 2 (columnSum d n 3) d room can head4"),true);
 add("same.row.one.selection",(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1&&!S.includes("previous_columns"),true);
 for(const [i,y]of [[0,12],[1,4],[2,2]])add("same.cell."+i,S.includes("twelveFourTwoCell q R "+i+" 0 0 "+y+" ad")&&S.includes("have d"+i+" : columnSum d n "+i+"="+y),{index:i,output:y});
 add("same.actual621.call",S.includes("actual_six_two_one_impossible (t-1) R r canR source")&&S.includes("wordPrefix q 3=[6,2,1]"),true);

 const AM=JSON.parse(I.accepted621.map),bodies=I.accepted621.bodies;
 add("621.actual.map",H.dig(I.accepted621.map).git_blob===newrow.authority.evidence_map,H.dig(I.accepted621.map));
 for(const r of I.accepted621.selected_records)add("621.record."+r.relative_path,pinOk(bodies[r.git_blob],r),r);
 const reg=JSON.parse(bodies[newrow.authority.registry.git_blob]),out=JSON.parse(bodies[newrow.authority.outcome_blob]),done=JSON.parse(bodies[newrow.authority.completion_blob]);
 add("621.registry.copy",I.candidate.registry_copy===bodies[newrow.authority.registry.git_blob],true);
 add("621.registry.record",same(reg[newname],newrow.original_acceptance_record),reg[newname]);
 add("621.original.source",pinOk(I.accepted621.source,newrow.source)&&same(newrow.source,out.source)&&same(newrow.source,reg[newname].source),newrow.source);
 add("621.original.audit",pinOk(I.accepted621.audit,out.audit)&&same(out.audit,reg[newname].audit),out.audit);
 add("621.original.object.metadata",same(newrow.object,out.object)&&same(out.object,reg[newname].object)&&out.object.sha256===AM.raw_object.sha256&&out.object.bytes===AM.raw_object.bytes&&out.object.git_blob===AM.raw_object.logical_git_blob,out.object);
 add("621.source.imports",same(im(I.accepted621.source),newrow.imports)&&same(P.graph[newname],newrow.imports),newrow.imports);
 const endpoint=decl(I.accepted621.source,"actual_six_two_one_impossible").split(" := by")[0];
 add("621.actual.public.api",endpoint==="theorem actual_six_two_one_impossible\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[6,2,1]) : False",endpoint);
 add("621.outcome.accepted",out.status==="SCOPED_RESEARCH_ACCEPTANCE"&&out.module===newname&&out.all_actions===4&&out.full_theorem_assertions===4,out.status);
 add("621.four.action.names",same(out.actions.map(a=>a.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"]),out.actions.map(a=>a.name));
 for(const a of out.actions){
  const rr=AM.files.find(r=>r.relative_path.endsWith("/"+a.name+".json")),lr=AM.files.find(r=>r.relative_path.endsWith("/"+a.name+".log"));
  add("621.action."+a.name,a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&same(a,JSON.parse(bodies[rr.git_blob])),a);
  add("621.log."+a.name,H.dig(bodies[lr.git_blob]).sha256===a.log_sha256,{log:lr,recorded:a.log_sha256});
 }
 add("621.completion",done.status==="SCOPED_RESEARCH_ACCEPTANCE"&&same(done.targets,[newname])&&done.successful_proof_actions===4&&done.accepted_registry.git_blob===newrow.authority.registry.git_blob,done);
 add("621.allowed.axioms",Object.keys(out.axioms).length===4&&Object.values(out.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))),out.axioms);
 add("621.no.old.replay.credit",done.accepted_dependency_compilations===0&&done.accepted_dependency_replays===0&&AM.original_interrupted_status==="UNKNOWN_ABANDONED_AFTER_HOST_LOSS_WITHOUT_RESULT",AM.qualification);
 const PM=JSON.parse(I.inherited_peer.map);
 add("old.peer.pin",H.dig(I.inherited_peer.map).git_blob==="96693022a141480f0c3f796cb0ec3381e37071a5",H.dig(I.inherited_peer.map));
 add("old.peer.status",PM.passed===961&&PM.failed===0&&PM.assessment_count===24&&PM.native_actions===0,{passed:PM.passed,failed:PM.failed,assessments:PM.assessment_count});
 for(const r of PM.files)add("old.peer.payload."+r.relative_path,pinOk(I.inherited_peer.files[r.relative_path],r),{git_blob:r.git_blob});
 return {schema:"p196.1242.executed-source-review-checks.v1",check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,checks,native_actions:0,provider_rebuilds:0,provider_replays:0,graph_certificate_replays:0,object_bytes_read:0};
};
if(typeof require!=='undefined'&&require.main===module){const fs=require('fs');const I=JSON.parse(fs.readFileSync(process.argv[2]||'review_inputs.json','utf8'));const R=check1242(I,H);fs.writeFileSync(process.argv[3]||'checks.json',JSON.stringify(R,null,2)+'\n');process.stdout.write(JSON.stringify({passed:R.check_count-R.failure_count,failed:R.failure_count})+'\n');process.exitCode=R.failure_count?1:0;}
