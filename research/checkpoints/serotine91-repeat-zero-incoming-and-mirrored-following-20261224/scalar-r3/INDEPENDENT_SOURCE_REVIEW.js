
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewScalarR3(packetText) {
  const checks=[], C=(label,ok,details)=>{if(!ok)throw Error(label);checks.push({status:"PASS",label,...(details?{details}:{})});};
  const P=s=>{const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
  const E=(a,b)=>canon(a)===canon(b);
  const packet=JSON.parse(packetText),f=packet.files,txt=n=>f[n].content;
  C("Exact complete R3 packet",E(P(packetText),{bytes:1925618,sha256:"8703d7635d6cc6bb5f510bb4233a3253727bd7350226c0a98852f7404bdbad9f",git_blob:"50ffab3ed334e098336e62631a892f5d29823a81"}));
  C("All twenty-one current and historical files retained",Object.keys(f).length===21);
  for(const [n,v] of Object.entries(f))C("Whole file identity: "+n,!n.startsWith("/")&&!n.split("/").includes("..")&&E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}));
  const source=txt("ElevenFiveFourFiveNextScalar.r3.lean.txt"),audit=txt("ImportedAudit.lean.txt");
  const prior=JSON.parse(txt("history/R2_SOURCE_PACKET.json")),old=prior.files["ElevenFiveFourFiveNextScalar.r2.lean.txt"].content;
  const meta=JSON.parse(txt("ENDPOINTS.json")),om=JSON.parse(prior.files["ENDPOINTS.json"].content),recipe=JSON.parse(txt("DELTA_RECIPE.json"));
  const provenance=JSON.parse(txt("PROVENANCE_R3.json")),priorReview=JSON.parse(txt("history/R2_SOURCE_REVIEW.json"));
  C("Source identity is current in packet, metadata, recipe and provenance",[packet.source,meta.source,recipe.current_source,provenance.source].every(x=>E(x,P(source))));
  C("Full audit identity is unchanged in every current descriptor",[packet.audit,meta.audit,provenance.audit].every(x=>E(x,P(audit)))&&audit===prior.files["ImportedAudit.lean.txt"].content);
  C("Exact independently reviewed R2 source and review history",P(txt("history/R2_SOURCE_PACKET.json")).git_blob==="76f1b627dcd1dd7c062f19d9c4dd0386f09df5f4"&&P(txt("history/R2_SOURCE_REVIEW.json")).git_blob==="33aed5a6765dc7ad013cbf913ca5e1d1f414cbe0"&&E(priorReview.source,P(old)));
  C("One explicit private replacement, no additional whole-file edit",recipe.edits.length===1&&recipe.edits[0].kind==="replace_exact_private_classifier_block_with_isolated_helpers_and_dispatch");
  const e=recipe.edits[0];
  C("Recorded original private region is unique and at its exact offset",old.indexOf(e.before)===e.offset_utf16&&old.lastIndexOf(e.before)===e.offset_utf16);
  C("Complete forward reconstruction",old.slice(0,e.offset_utf16)+e.after+old.slice(e.offset_utf16+e.before.length)===source);
  C("Complete inverse reconstruction",source.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after&&source.slice(0,e.offset_utf16)+e.before+source.slice(e.offset_utf16+e.after.length)===old);
  C("Baseline source pin matches actual previous source",E(recipe.baseline_source,P(old))&&E(prior.source,P(old)));
  function declarations(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b/gm)],out={};for(let i=0;i<ms.length;i++)out[ms[i][1]]=s.slice(ms[i].index,i+1<ms.length?ms[i+1].index:s.length);return out;}
  const od=declarations(old),nd=declarations(source),head=d=>d.slice(0,d.indexOf(" := by\n"));
  for(const name of ["mid_division","small_two_step_values","five_predecessor_q_values","following_q_bound","value_of_add_eq"])
    C("Existing arithmetic helper preserved: "+name,nd[name].trimEnd()===od[name].trimEnd());
  C("Complete NineRows definition, order and seven correlations unchanged",nd.NineRows===od.NineRows);
  C("Entire public theorem, proof, namespace ending and axiom print unchanged",source.slice(source.indexOf("theorem following_nine_rows\n"))===old.slice(old.indexOf("theorem following_nine_rows\n")));
  C("Public declaration pin is exact",E(P(nd.following_nine_rows),recipe.preserved_public_declaration));
  C("Only private unused binder spelling changes",head(nd.nine_rows_of_allowed_q).replace("(_hrbound : r≤18)","(hrbound : r≤18)")===head(od.nine_rows_of_allowed_q));
  const newNames=["scalar_bit_cases","allowed_q_not_small","allowed_q_not_seven_eight","allowed_q_not_ten_twelve","allowed_q_not_large","nine_rows_two_zero","nine_rows_two_one","nine_rows_three_zero","nine_rows_three_one","nine_rows_four_zero","nine_rows_four_one"];
  C("Exactly eleven new helpers, all private",E(Object.keys(nd).filter(n=>!od[n]),newNames)&&newNames.every(n=>nd[n].startsWith("private theorem "+n)));
  C("One unchanged public endpoint and public definition",E([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),["following_nine_rows"])&&E([...source.matchAll(/^def (\w+)/gm)].map(m=>m[1]),["NineRows"]));

  const publicType=head(nd.following_nine_rows).slice("theorem following_nine_rows\n".length);
  const rowBody=nd.NineRows.slice(nd.NineRows.indexOf(" :=\n")+5).trim();
  C("Metadata full public type is the current declaration",meta.endpoints[0].type===publicType);
  C("Full nine-row expansion matches current definition",meta.endpoints[0].expanded_type===publicType.replace("NineRows x t r q eta theta phi",rowBody));
  C("Whole endpoint metadata matches the previously reviewed public API",E(meta.endpoints,om.endpoints)&&meta.module===om.module);
  const a0=audit.indexOf("example\n"),a1=audit.indexOf(" := by\n",a0),auditProof=audit.slice(a1);
  C("Metadata and direct declaration audit renderers both reproduce full bytes",audit.slice(0,a0)+"example\n"+meta.endpoints[0].expanded_type+auditProof===audit&&audit.slice(a0+8,a1)===publicType.replace("NineRows x t r q eta theta phi",rowBody));
  C("One complete example and exact axiom command",(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes(meta.endpoints[0].axiom_command));
  C("Sole Foundation import and all four source options unchanged",E(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&E(source.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&source.includes("set_option maxHeartbeats 4000000"));
  C("No bypass, custom elaboration, linter suppression or native decision procedure",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|elab|macro|by_contra)\b/.test(source)&&!/\blinter\.|maxHeartbeats\s+0|trustLevel/.test(source));
  C("Global unfolded-goal fallthrough removed",!source.includes("unfold NineRows")&&!source.includes("first | decide | omega")&&!source.includes("all_goals"));
  const rows=[...nd.NineRows.matchAll(/\(x=(\d+) ∧ t=(\d+) ∧ r=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  C("All nine literal rows are retained",rows.length===9);
  const terms=source.split("\n").filter(l=>l.trim().startsWith("exact Or."));
  C("Exactly nine explicit constructors",terms.length===9);
  terms.forEach((line,i)=>C("Exact disjunction path and seven reflexive fields for row "+(i+1),(line.match(/Or\.inr/g)||[]).length===i&&(line.match(/Or\.inl/g)||[]).length===(i<8?1:0)&&(line.match(/\brfl\b/g)||[]).length===7&&(line.match(/\(/g)||[]).length===(line.match(/\)/g)||[]).length));
  const qSub=[...source.matchAll(/have hq[A-Za-z]+ : q=(\d+) := value_of_add_eq q (\d+) (\d+) hq/g)].map(m=>m.slice(1).map(Number));
  C("All twenty closed q substitutions use the retained addition equation",qSub.length===20&&qSub.every(([v,b,c])=>c>=b&&v===c-b&&(b===10||b===20)));
  C("Last case uses exact r addition cancellation",nd.nine_rows_four_one.includes("have hrNine : r=9 := value_of_add_eq r 10 19 hr"));
  C("Only six closed numeral inequalities use decide",(source.match(/\(by decide\)/g)||[]).length===6&&!source.includes("first |"));
  C("Bit splitter and four exclusions have only their stated scalar premises",nd.scalar_bit_cases.includes("n=0 ∨ n=1 := by omega")&&nd.allowed_q_not_small.includes("(hSmall : q≤3)")&&nd.allowed_q_not_seven_eight.includes("(hBad : q=7 ∨ q=8)")&&nd.allowed_q_not_ten_twelve.includes("(hBad : q=10 ∨ q=11 ∨ q=12)")&&nd.allowed_q_not_large.includes("(hLarge : 16≤q)"));
  const pairs=[
    {x:2,eta:0,t:4,dt:0,name:"nine_rows_two_zero",hr:"(hr : r=9+theta)"},
    {x:2,eta:1,t:5,dt:0,name:"nine_rows_two_one",hr:"(hr : r=11+theta)"},
    {x:3,eta:0,t:6,dt:0,name:"nine_rows_three_zero",hr:"(hr : r=13+theta)"},
    {x:3,eta:1,t:7,dt:0,name:"nine_rows_three_one",hr:"(hr : r=15+theta)"},
    {x:4,eta:0,t:8,dt:0,name:"nine_rows_four_zero",hr:"(hr : r=17+theta)"},
    {x:4,eta:1,t:9,dt:1,name:"nine_rows_four_one",hr:"(hr : r+10=19+theta)"}
  ];
  for(const z of pairs)C("Dispatcher preserves the defining t/dt balance for "+z.name,z.t===2*z.x+z.eta&&z.dt===Math.floor((z.t+1)/10)&&nd[z.name].includes(z.hr)&&nd[z.name].includes("NineRows "+z.x+" "+z.t+" r q "+z.eta+" theta phi")&&nd.nine_rows_of_allowed_q.includes("exact "+z.name+" r q theta phi dr"));
  C("All six dispatcher branches substitute actual t/dt before the isolated call",(nd.nine_rows_of_allowed_q.match(/subst t\n\s+subst dt/g)||[]).length===6&&(nd.nine_rows_of_allowed_q.match(/\(by simpa only using hr\)/g)||[]).length===6);
  const trace=JSON.parse(txt("CASE_TRACE.json")),seen=new Set(),survivors=[],caseChecks=[];
  C("Fixed trace contains only the supplied twenty-four original proof cuts",trace.cases.length===24&&trace.survivor_count===9);
  for(const c of trace.cases){
    const id=[c.x,c.eta,c.theta,c.phi].join("/");
    const vals=[c.x,c.t,c.r,c.q,c.eta,c.theta,c.phi];
    const recognized=pairs.some(p=>p.x===c.x&&p.eta===c.eta&&p.t===c.t&&p.dt===c.dt)&&[0,1].includes(c.theta)&&[0,1].includes(c.phi)&&!seen.has(id);
    seen.add(id);
    const balances=c.t===2*c.x+c.eta&&c.dt===Math.floor((c.t+1)/10)&&c.r+10*c.dt===2*c.t+1+c.theta&&c.dr===Math.floor(c.r/10)&&c.q+10*(c.dr+1)===2*c.r+c.phi;
    const reason=c.t+c.theta>9?"T_back_balance":c.r+c.phi<10?"R_back_balance":c.q<=3?"allowed_q_not_small":[7,8].includes(c.q)?"allowed_q_not_seven_eight":[10,11,12].includes(c.q)?"allowed_q_not_ten_twelve":c.q>=16?"allowed_q_not_large":"surviving_NineRows_constructor";
    const survivor=reason==="surviving_NineRows_constructor";
    C("Supplied proof cut "+id+": actual balances and disposition",recognized&&balances&&reason===c.reason&&(!survivor||rows.some(r=>E(r,vals))));
    if(survivor)survivors.push(vals);caseChecks.push({id,balances,reason});
  }
  C("Surviving constructor rows cover exactly the old NineRows list in order",E(survivors,rows));

  const custody=JSON.parse(txt("history/R2_COMPLETE_FAILURE_CUSTODY.json")),binding=custody.binding;
  C("Complete original R2 custody authority retained",P(txt("history/R2_COMPLETE_FAILURE_CUSTODY.json")).git_blob==="4257044c1f08d026ff0a929d3107fbcab1319a91"&&E(provenance.actual_r2_failure,P(txt("history/R2_COMPLETE_FAILURE_CUSTODY.json"))));
  C("Actual R2 candidate/run/job/attempt are exact",binding.candidate==="f2a80c2028ac6ea1f9fd0f2d96353f3f6e2a2d37"&&binding.run===51909382398&&binding.job===160490909367&&binding.attempt===1);
  C("Failure diagnostic remains unlocalized",binding.literal_diagnostic==="INTERNAL PANIC: out of memory\n"&&binding.missing_declaration_position===true&&binding.claimed_failure_location===null&&packet.source_repair.claimed_oom_declaration===null);
  const compile=binding.compile;
  C("Actual failed source and full audit match the preserved baseline",compile.source_sha256===P(old).sha256&&compile.audit_source_sha256===P(audit).sha256);
  C("Exact original failure receipt, duration and unchanged historical limits",compile.stage==="compile"&&compile.exit_code===1&&compile.status==="FAIL"&&compile.seconds===240.56886520400002&&E(compile.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&compile.LEAN_NUM_THREADS==="1"&&compile.command.includes("-DwarningAsError=true")&&compile.command.includes("-j1"));
  C("All original twenty-seven present records and nineteen absences remain",Object.keys(custody.original).length===27&&Object.keys(custody.original_absent_members).length===19&&Object.values(custody.original).every(v=>E(P(v.content),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})));
  for(const [n,v]of Object.entries(f).filter(([n])=>n.startsWith("original_r2/")))C("Current projected failure member is exact: "+n,custody.original[n.slice("original_r2/".length)]?.content===v.content);
  const prefix="r91-q5-nine-rows-r2-run/";
  C("No object, replay, audit or physical compilation is claimed",["work/P196/Direct196Nongrowth/ElevenFiveFourFiveNextScalar.olean","modules/00-ElevenFiveFourFiveNextScalar/evidence/replay.json","modules/00-ElevenFiveFourFiveNextScalar/evidence/audit.json","modules/01-ElevenFiveFourFiveNextPhysical/evidence/compile.json"].every(n=>custody.original_absent_members[prefix+n]?.status==="ABSENT")&&custody.accepted_prefix.length===0);
  C("Prepared snapshot is distinguished from the one actual new compile",binding.new_native_executions===1&&binding.old_native_executions===0&&binding.prepared_result_counter_note.includes("PREPARED_ONLY"));
  C("Prior R0 timeout and R1 memory failure histories preserved separately",P(txt("history/R0_COMPLETE_FAILURE_CUSTODY.json")).git_blob==="69e70438e6ae196f1e1567c641f43e8366455eff"&&P(prior.files["history/R1_COMPLETE_FAILURE_CUSTODY.json"].content).git_blob==="f09389d7db03a154c953311551a8aa988050839a");
  C("Separate metadata-placement failure log remains exact",P(txt("history/R2_PREPARATION_METADATA_FAILURE.log")).git_blob==="6cc051b8e6c98354c26908cb9f0967341c099d98");
  C("No source-author native, provider acquisition, ref action or performance claim",E(packet.execution,{new_native_executions:0,old_native_executions:0,provider_acquisitions:0,ref_mutations:0})&&packet.source_repair.performance_verified===false&&packet.publication.candidate===null&&packet.publication.workflow_activated===false);
  const findings=[
    ["R3-1","The exact single replacement region is confined to the private classifier implementation. The inverse reconstructs the whole actual failed R2 source, including all unchanged public bytes."],
    ["R3-2","The five earlier arithmetic helpers and NineRows remain unchanged. The original public theorem, its proof, namespace ending and axiom print remain byte-identical."],
    ["R3-3","The private r<=18 premise remains present; only its unused binder spelling is changed to _hrbound. The public r bound and call argument retain their original spelling and location."],
    ["R3-4","The dispatcher uses the original x in {2,3,4} and eta bit to obtain exactly the six t/dt pairs (4,0),(5,0),(6,0),(7,0),(8,0),(9,1). It substitutes the actual defining equations before each helper call."],
    ["R3-5","The five t<9 branches reduce the r balance to r=2*t+1+theta. The t=9 branch retains r+10=19+theta and uses the original T-back bound to force theta=0."],
    ["R3-6","Each small helper uses the actual remaining bit cuts and r/q balances. The retained addition-cancellation helper is applied to closed offsets; Nat subtraction is justified by its equality premise."],
    ["R3-7","All twenty closed q substitutions match the displayed arithmetic. The two r=9,phi=0 arms contradict R-back directly; the t=9,theta=1 cuts are excluded by T-back before further branching."],
    ["R3-8","Four isolated lemmas exclude q<=3, q=7/8, q=10/11/12 and q>=16 from the unchanged allowed-Q cover. No extra Q premise is supplied to the public theorem."],
    ["R3-9","The nine surviving outcomes are constructed with the exact original disjunction paths and seven reflexive equalities. Both x=2,r=12 q=4/5 aliases and both x=4,r=17 q=14/15 aliases remain."],
    ["R3-10","The supplied twenty-four old proof cuts were checked as literal data against the original equations and retained result list. This is not a new inverse/orbit census or a global realization claim."],
    ["R3-11","The six uses of decide prove closed small-numeral inequalities only. Global NineRows unfolding and the previous first-decide-or-omega fallthrough are absent."],
    ["R3-12","The full imported audit expands all nine rows and every original public premise. Both metadata and direct-declaration renderings reproduce its exact 1954 bytes."],
    ["R3-13","The sole Foundation import, elaboration controls and four-million-heartbeat option remain unchanged. No axiom, unsafe mechanism, native_decide, linter suppression or custom elaborator is introduced."],
    ["R3-14","The retained R2 compile receipt reports an unlocalized memory panic after 240.56886520400002 seconds. No declaration position is supplied, so this proposed architecture is not a diagnosis of a specific failing lemma."],
    ["R3-15","The exact R0 timeout, R1 memory panic, preparation-only metadata-placement failure and R2 original custody remain separate. The R2 pre-execution zero snapshot is not relabeled as zero actual native work."],
    ["R3-16","This is an independent private-proof/API review. R3 compilation, warning-as-error behavior, replay, full audit acceptance and resource performance remain unverified; no original provider endpoint was reacquired."]
  ].map(([id,finding])=>({id,finding}));
  return {
    schema:"p196-independent-scalar-nine-r3-source-review-v1",
    status:"PASS_PRIVATE_CLASSIFIER_REFACTOR_FULL1_UNCHANGED_NATIVE_PENDING",
    reviewer:"/root/support_witness_lean",source_author:"/root/verification_route",architecture_proposer:"/root",
    module:packet.module,endpoints:packet.endpoints,packet:P(packetText),source:P(source),audit:P(audit),
    original_source:P(old),prior_source_packet:P(txt("history/R2_SOURCE_PACKET.json")),
    prior_independent_source_review:P(txt("history/R2_SOURCE_REVIEW.json")),
    check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
    reviewed_public_type:publicType,expanded_public_type:meta.endpoints[0].expanded_type,full_imported_audit:audit,
    preserved_helpers:["mid_division","small_two_step_values","five_predecessor_q_values","following_q_bound","value_of_add_eq"],
    new_private_helpers:newNames,case_validation:{supplied_count:trace.cases.length,checks:caseChecks,surviving_rows:survivors,new_assignment_search:0},
    inverse_delta:recipe,original_failure:{packet:P(txt("history/R2_COMPLETE_FAILURE_CUSTODY.json")),binding},
    current_file_pins:Object.fromEntries(Object.entries(f).map(([n,v])=>[n,P(v.content)])),
    public_statement_unchanged:true,public_proof_unchanged:true,full_audit_unchanged:true,correction_requested:false,
    execution:{javascript_byte_and_supplied_data_checks:true,host_calls:0,python_runs:0,native_runs:0,old_native_runs:0,provider_archive_acquisitions:0,provider_job_log_acquisitions:0,ref_mutations:0,new_assignment_search:0},
    limitations:["No R3 compilation, performance or canonical acceptance is claimed.","The actual R2 memory panic has no declaration position.","Only preserved immutable custody was inspected; original intake was not repeated."]
  };
}
