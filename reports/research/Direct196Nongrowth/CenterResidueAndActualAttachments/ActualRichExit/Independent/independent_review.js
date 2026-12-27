"use strict";
const H=new Function(input.hash_code+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.parser_code+";return {decl,compact,prop,project,spine,afterArrows,binders,trimComments,closeAt,outer,topAt};")();
const checks=[],findings=[];
function check(name,ok,evidence){checks.push({name,pass:!!ok,evidence:evidence===undefined?null:evidence});if(!ok)throw Error("CHECK_FAILED "+name);}
function eq(name,a,b){check(name,P.compact(a)===P.compact(b),{actual:pin(a),expected:pin(b)});}
function exact(name,a,b){check(name,a===b,{actual:pin(a),expected:pin(b)});}
function has(name,s,t){check(name,P.compact(s).includes(P.compact(t)),t);}
function splitOr(n){return n.kind==="or"?[...splitOr(n.left),...splitOr(n.right)]:[n];}
function mapTokens(s,m){return s.replace(/[A-Za-z_][A-Za-z0-9_]*/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function args(s){const r=[];let i=0;while(i<s.length){while(i<s.length&&/\s/.test(s[i]))i++;if(i===s.length)break;let j=i;if("([{".includes(s[i]))j=P.closeAt(s,i)+1;else{while(j<s.length&&!/\s/.test(s[j]))j++;}r.push(s.slice(i,j));i=j;}return r;}
function app(body,name,next){const p=body.indexOf(name);check("call occurrence "+name,p>=0&&body.indexOf(name,p+name.length)<0);let tail=body.slice(p+name.length);if(next)tail=tail.slice(0,tail.indexOf(next));return args(tail);}
function helper(s,name){const needle="private theorem "+name,p=s.indexOf(needle);if(p<0)return null;let q=s.indexOf("\nprivate theorem ",p+needle.length),r=s.indexOf("\ntheorem ",p+needle.length);if(q<0||r>=0&&r<q)q=r;if(q<0)q=s.length;return s.slice(p,q).trim();}
function take(n,names,label){const env={};let k=0;while(k<names.length){if(n.kind==="exists"){const ns=n.binders.startsWith("(")?P.binders(n.binders).names:n.binders.split(/\s+/);for(const b of ns){check(label+" same existential "+b,names[k]===b,{expected:b,actual:names[k]});k++;}n=n.body;continue;}if(n.kind==="and"&&k<names.length-1){env[names[k++]]=n.left;n=n.right;}else{env[names[k++]]=n;if(k!==names.length)throw Error("pattern excess "+label);}}return env;}
function typedHave(body,name){const rx=new RegExp("have "+name+"\\s*:\\s*([\\s\\S]*?)\\s*:=");const m=body.match(rx);if(!m)throw Error("missing typed "+name);return m[1].trim();}
function derivedAliases(s,a){const out=[];function walk(s,a,path){if(P.compact(s.raw)===P.compact(a.raw))return;if(s.kind==="atom"){out.push({path,from:s.raw,to:a.raw});return;}check("audit shape "+path,s.kind===a.kind,{source:s.kind,audit:a.kind});if(s.kind==="forall"||s.kind==="exists"){eq("audit binder "+path,s.binders,a.binders);walk(s.body,a.body,path+"/body");}else{walk(s.left,a.left,path+"/1");walk(s.right,a.right,path+"/2");}}walk(s,a,"parent");return out;}
function onlyChange(a,b){const out=[];function walk(a,b,path){if(P.compact(a.raw)===P.compact(b.raw))return;if(a.kind!==b.kind||a.kind==="atom"){out.push({path,old:a,new:b});return;}if(a.kind==="forall"||a.kind==="exists"){eq("retained witness "+path,a.binders,b.binders);walk(a.body,b.body,path+"/body");}else{walk(a.left,b.left,path+"/1");walk(a.right,b.right,path+"/2");}}walk(a,b,"guarded");return out;}
const B=input.bodies;
for(const [name,s]of Object.entries(B)){const p=pin(s),expected=input.pins[name];check("complete file identity "+name,expected&&JSON.stringify(p)===JSON.stringify(expected),p);}
const endpoint="actual196_older_third_group3_matched_nine_exit";
const current=P.decl(B.current,"theorem "+endpoint),old=P.decl(B.original,"theorem "+endpoint),r1=P.decl(B.r1,"theorem "+endpoint),r2=P.decl(B.r2,"theorem "+endpoint);
const audit=P.decl(B.audit,"example");
const phase=P.decl(B.phaseSource,"theorem actual196_older_third_group3_matched_nine_phase"),phaseAudit=P.decl(B.phaseAudit,"example");
const exit=P.decl(B.exitSource,"theorem physical_matched_nine_first_exit"),exitAudit=P.decl(B.exitAudit,"example");
const mid=P.decl(B.midpointSource,"theorem physical_matched_nine_first_exit_midpoint"),midAudit=P.decl(B.midpointAudit,"example");
check("public24 arity",current.names.length===24,current.names);
for(let i=0;i<current.names.length;i++)check("public input retained "+(i+1),current.names[i]===phase.names[i],current.names[i]);
exact("original full public signature",current.header.slice(current.marker.length),old.header.slice(old.marker.length));
exact("R1 full public signature",current.header.slice(current.marker.length),r1.header.slice(r1.marker.length));
exact("R2 full public signature",current.header.slice(current.marker.length),r2.header.slice(r2.marker.length));
eq("whole24 inherited domain",current.domain,phase.domain);
eq("complete expanded audit domain",audit.domain,current.domain);
check("one public endpoint",B.current.match(/^theorem /gm).length===1);
check("two local helper declarations",B.current.match(/^private theorem /gm).length===2);
const clean=P.trimComments(B.current);
check("no holes/custom axioms/native proof shortcuts",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(clean));
check("source axiom query",B.current.includes("#print axioms "+endpoint));
check("audit check and print",B.audit.includes("#check @P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit."+endpoint)&&B.audit.includes("#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit."+endpoint));
const expectedImports=["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNinePhase","P196.Direct196Nongrowth.ResidualThirdMatchedNineMidpoint"];
check("exact current imports",JSON.stringify([...B.current.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(expectedImports),expectedImports);
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("option retained "+option,B.current,"set_option "+option);
for(const name of ["same_canonical_next_columns","same_actual_adjacent_columns"]){exact("literal donor helper "+name,helper(B.current,name),helper(B.donor,name));check("original missing "+name,helper(B.original,name)===null);}
check("R1 nested scope blocker preserved",helper(B.r1,"same_canonical_next_columns")===null&&helper(B.r1,"same_actual_adjacent_columns")!==null);
const direct=input.r2_delta.prepend,insert=input.r2_delta.replacement_prefix,at=B.original.indexOf(input.r2_delta.before);
exact("R2 exact construction",B.r2,direct+B.original.slice(0,at)+insert+B.original.slice(at+1));
exact("R2 inverse to original",B.r2.slice(direct.length).replace(insert,"\n"),B.original);
exact("current one final proof repair inverse",B.current.replace(input.final_delta.new,input.final_delta.old),B.r2);
check("final proof edit unique",B.r2.split(input.final_delta.old).length===2&&B.current.split(input.final_delta.new).length===2);
check("audit unchanged",pin(B.audit).git_blob==="f8e83f95f06fb08321838689e044aa938fadede0");
for(const n of ["representation_next","canonical_admissible","numeric196_width_bounds","orbit_add"])check("Foundation public provider "+n,new RegExp("^theorem "+n+"\\b","m").test(B.foundation));
check("Foundation has no borrowed private helpers",!/^theorem same_canonical_next_columns\b/m.test(B.foundation)&&!/^theorem same_actual_adjacent_columns\b/m.test(B.foundation));
check("public canonical columns provider",/^theorem canonical_columns_agree\b/m.test(B.canonicalProvider)&&B.canonicalProvider.includes("namespace DecimalPrefixObstruction"));
check("canonical provider imports exact Foundation",B.canonicalProvider.startsWith("import P196.Foundations.LychrelDigitSums\n"));
has("canonical representation call",helper(B.current,"same_canonical_next_columns"),"representation_next n d (columnSum d L) L hd (fun _ _ => rfl)");
has("canonical equality call",helper(B.current,"same_canonical_next_columns"),"DecimalPrefixObstruction.canonical_columns_agree (step n) y e (nextWidth (columnSum d L) L) W hy he");
has("canonical finite-range transport",helper(B.current,"same_canonical_next_columns"),"(hrep i (by omega)).symm.trans (hcols i (by omega))");
has("orbit_add exact namespace",helper(B.current,"same_actual_adjacent_columns"),"LychrelCertificates.orbit_add 196 (t-q) 1");
has("actual clock subtraction identity",helper(B.current,"same_actual_adjacent_columns"),"show t-q+1 = t-(q-1) by omega");
has("same actual successor use",helper(B.current,"same_actual_adjacent_columns"),"same_canonical_next_columns (orbit 196 (t-q)) d e L W hd heStep");
const C=P.prop(current.result),A=P.prop(audit.result),PH=P.prop(phase.result),PA=P.prop(phaseAudit.result);
check("result is parent conjunction",C.kind==="and");
eq("whole inherited parent literal",C.left.raw,phase.result);
eq("whole expanded inherited audit literal",A.left.raw,phaseAudit.result);
const aliases=derivedAliases(PH,PA),aliasMap=new Map();
for(const q of aliases){const k=P.compact(q.from),v=P.compact(q.to);check("unambiguous inherited expansion "+q.path,!aliasMap.has(k)||aliasMap.get(k)===v,{from:k,to:pin(q.to)});aliasMap.set(k,v);}
check("17 inherited expansion patterns",aliasMap.size===17,aliasMap.size);
let expanded=P.compact(C.right.raw);for(const [k,v]of [...aliasMap].sort((a,b)=>b[0].length-a[0].length))expanded=expanded.split(k).join(v);
check("complete new literal audit expansion",expanded===P.compact(A.right.raw),{expanded:pin(expanded),audit:pin(P.compact(A.right.raw))});
const changes=onlyChange(PH.right,C.right);
check("one guarded extension only",changes.length===1,changes.map(d=>({path:d.path,oldKind:d.old.kind,newKind:d.new.kind})));
const change=changes[0],extended=P.spine(change.new);
check("R2 constructor blocker explicitly detected",extended.length===8&&P.spine(P.prop(exit.result).left).length===6&&r2.body.includes("exact ⟨hRich.1, ⟨matchedStop, hMatched⟩"),{written_fields:8,first_bundle_fields:6});
eq("old matched existential wholly retained",extended[6].raw,change.old.raw);
const base=P.project(PH,[1,1]);
const projections=[...current.body.matchAll(/have (hUB|hBC|hBZero|hCZero)[\s\S]*?:=[ \n]+hBase((?:\.[12])+)/g)];
check("four inherited long projections",projections.length===4);
for(const m of projections){const p=m[2].slice(1).split(".").map(Number),value=P.project(base,p).raw;eq("actual projection "+m[1],value,typedHave(current.body,m[1]));}

const guards=["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"];
const guarded=P.afterArrows(PH.right,guards);
const recordNames=["hA14","hE9","j","k","J","K","hRows","m","N","hM","hMNot0","hMNot1","hMNot2","hCorner","s","P","hSRecord","v","R","hVRecord","w","Q","hWRecord","hExtra"];
const env=take(guarded,recordNames,"actual chain");
eq("conclusion-only M11 guard",env.hExtra.left.raw,"columnSum m N 1 = 11");
const xnames=["x","T","hx","hT12","hXW","hPred","hSix","hFive","hPairs","hXGrow","hQT","hClocks","hNT","hLT","hForbidden","hSurvives","hUniform","hExistingFifteen","hSeventh","hPhaseExisting"];
Object.assign(env,take(env.hExtra.right,xnames,"same X chain"));
const rowsNames=["hj","hk","hJCWidth","hKJWidth","_hJPrefix","_hKPrefix","hJZero","hKZero","hK5","hKLow","hJLow","hCLow","hBLow","hJBack","hSixCases"];
Object.assign(env,take(env.hRows,rowsNames,"J K ports"));
const mNames=["hm","hKN","hLN","hN13","_hL17","_hOldMPrefix","hMGrow","hMK","_hMMatch","hMFive","hMLowMatch","_hMCases"];
Object.assign(env,take(env.hM,mNames,"M frame"));
const expectedRows={
hj:"Canonical (orbit 196 (t-6)) j J",hk:"Canonical (orbit 196 (t-7)) k K",hJCWidth:"J=C",hKJWidth:"K=J",
hJZero:"carry (columnSum j J) J=0",hKZero:"carry (columnSum k K) K=0",hK5:"columnSum k K 5=12",
hKLow:"carry (columnSum k K) 6=1",hJLow:"carry (columnSum j J) 6=0",hCLow:"carry (columnSum c C) 6=1",hBLow:"carry (columnSum b B) 6=0",hJBack:"backCarry (columnSum j J) J 6=1",
hm:"Canonical (orbit 196 (t-8)) m N",hKN:"K=N+1",hLN:"L=N+4",hN13:"13≤N",hMGrow:"carry (columnSum m N) N=1",
hMK:"∀ i, i<K → nextColumns (columnSum m N) N i=columnSum k K i",
hMFive:"columnSum m N 5=6+9*backCarry (columnSum m N) N 5",hMLowMatch:"carry (columnSum m N) 6=backCarry (columnSum m N) N 5"};
for(const [k,v]of Object.entries(expectedRows))eq("retained actual field "+k,env[k].raw,v);
eq("same group guard",env.hPhaseExisting.left.raw,"wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]");
eq("F6 remains conclusion guard",env.hPhaseExisting.right.left.raw,"columnSum f U 5=6");
eq("original stop predicate retained",env.hPhaseExisting.right.right.raw,change.old.raw);
eq("M6 implication from same seventh record",env.hSeventh.right.left.raw,"columnSum f U 5=6 → columnSum m N 6=3 ∨ columnSum m N 6=12");
check("both F5 inherited alternatives",env.hSixCases.kind==="or");
const six=P.spine(env.hSixCases.left),fifteen=P.spine(env.hSixCases.right);
eq("F6 branch discriminator",six[0].raw,"columnSum f U 5=6");
eq("F15 branch discriminator",fifteen[0].raw,"columnSum f U 5=15");
for(const [q,i,v]of [["k",4,0],["c",5,0],["b",6,1]]){const W={k:"K",c:"C",b:"B"}[q];eq("F6 reflected "+q,six[i].raw,"backCarry (columnSum "+q+" "+W+") "+W+" 6="+v);}
has("F15 exclusion only inside F6 guard",current.body,"False.elim ((by decide : (15 : Nat) ≠ 6) (hFifteen.1.symm.trans hF6))");
const parentCall=app(current.body,"ActualElevenOlderThirdGroupThreeMatchedNinePhase.actual196_older_third_group3_matched_nine_phase","\n  have hBase");
check("same24 parent arguments",JSON.stringify(parentCall)===JSON.stringify(current.names),parentCall);
for(const [q,d,e,W,Z,hd,he]of [[7,"k","j","K","J","hk","hj"],[6,"j","c","J","C","hj","hc"],[5,"c","b","C","B","hc","hb"],[4,"b","f","B","U","hb","hf"]])has("actual canonical adjacent map "+q,current.body,"same_actual_adjacent_columns t "+q+" "+d+" "+e+" "+W+" "+Z+" (by omega) (by decide) "+hd+" "+he);
for(const [r,W,time]of [["m","N",8],["k","K",7],["j","J",6],["c","C",5],["b","B",4]])has("canonical admissibility "+r,current.body,"NormalizationBridge.canonical_admissible (orbit 196 (t-"+time+")) "+r+" "+W);
for(const [name,W]of [["hJN","J"],["hCN","C"],["hBN","B"],["hUN","U"]])eq("derived common width "+name,typedHave(current.body,name),W+"=N+1");
has("actual width bound provider",current.body,"DecimalWidthGrowth.numeric196_width_bounds t");
has("current canonical width identification",current.body,"DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d z L D hd hz");
has("derived original time",current.body,"have ht27 : 27 ≤ t := by omega");
check("universal linear time consequence",2*(13+4)-7===27,{minimum_N:13,actual_L:"N+4",width_bound:"2*L<=t+7",consequence:"27<=t"});
const call=app(current.body,"ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint","\n  have hRich");
const exp=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","(backCarry (columnSum m N) N 5)","hmAdm","hkN","hjN","hcN","hbN","(by omega)","hMGrow","hKZeroN","hJZeroN","hCZeroN","hBZeroN","hMKAt","hKJAt","hJCAt","hCBAt","hBFAt","hMFive","hMLowMatch","hKLow","hJLow","hCLow","hBLow","hKBackN","hJBackN","hCBackN","hBBackN","hM6","hN13","hK5"];
check("full37 supplier arity",mid.names.length===37&&call.length===37);
for(let i=0;i<37;i++)eq("supplier argument "+(i+1)+" "+mid.names[i],call[i],exp[i]);
eq("supplier37 unchanged audit domain",mid.domain,midAudit.domain);
eq("supplier37 exact literal audit result",mid.result,midAudit.result);
eq("exit37 audit domain",exit.domain,exitAudit.domain);
eq("exit37 literal audit result",exit.result,exitAudit.result);
eq("midpoint whole exit result",P.prop(mid.result).left.raw,exit.result);
const generic=P.spine(P.prop(exit.result));
const map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)"};
const components=P.spine(generic[0]);
check("six frontier components",components.length===6);
for(let i=0;i<6;i++)eq("complete frontier component "+(i+1),extended[i].raw,mapTokens(components[i].raw,map));
const renPhase=mapTokens(generic[1].raw,{j:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf"});
eq("complete phase certificate from supplier",extended[6].raw,mapTokens(renPhase,{m:map.m,k:map.k}));
const renExit=mapTokens(generic[2].raw,{cut:"matchedStop",i:"matchedColumn",n:"matchedCount",h:"matchedHalf"});
const appliedExit=P.prop(mapTokens(renExit,map)),actualExit=extended[7];
check("same chosen stop binder",actualExit.kind==="exists"&&actualExit.binders==="matchedStop");
eq("complete exit and both phase arms",actualExit.body.left.raw,appliedExit.body.raw);
eq("additional midpoint on same stop",actualExit.body.right.raw,"2*matchedStop≤N");
const genExitParts=P.spine(generic[2].body);
check("complete eight exit families",splitOr(genExitParts[5]).length===8,splitOr(genExitParts[5]).length);
for(let i=0;i<8;i++)check("exit family retained "+(i+1),P.compact(actualExit.body.raw).includes(P.compact(mapTokens(mapTokens(splitOr(genExitParts[5])[i].raw,{cut:"matchedStop"}),map))));
check("both phase3 and phase6 retained",P.compact(actualExit.body.raw).includes("phaseBase(matchedStop-7)=3")&&P.compact(actualExit.body.raw).includes("phaseBase(matchedStop-7)=6"));
has("original matched witness selected",current.body,"obtain ⟨matchedStop, hMatched⟩ := hPhaseExisting hGroup hF6");
has("supplier cut inspected",current.body,"obtain ⟨cut, hCut, hExit⟩ := hRich.2.2");
has("earlier cut contradiction",current.body,"hCut.2.2.1 (hMatched.2.2.2.1 cut hCut.1 hEarlier)");
has("later cut contradiction",current.body,"hMatched.2.2.1 (hCut.2.2.2.1 matchedStop hMatched.1 hLater)");
has("same witness substitution",current.body,"subst cut");
has("midpoint applied to original witness",current.body,"hWrapped.2 matchedStop hExit.1 hMatched.2.2.1 hMatched.2.2.2.1");
has("final constructor repaired",current.body,input.final_delta.new);
const auditCall=app(audit.body,"P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit."+endpoint,null);
check("full24 audit application",JSON.stringify(auditCall)===JSON.stringify(current.names),auditCall);
for(const [k,v]of Object.entries(input.manual_obligations))check("inspected "+k,v===true);

findings.push(
"Complete original24 domain and entire phase parent are retained; all new conditions remain conclusion-side.",
"The original source lacks the adjacent-row private helper. R1 adds it but still references a private canonical helper. Both failures are static visibility findings, not native logs.",
"R2 binds both literal donor helpers and the explicit accepted PrefixObstruction import. A further final-constructor mismatch was found because the written target flattens six frontier components.",
"The current proof-only successor repairs that constructor without changing any public or audit byte.",
"Seventeen exact alias-expansion rules are authenticated by the already-reviewed phase source/audit pair; every occurrence is bound and the complete new audit expansion matches.",
"The canonical provider body was recovered from a previously held complete added-file diff, with exact Git/bytes/SHA matching the retained carrier map. No Git access or new binary verification occurred.",
"The original witness hierarchy j,k,m,s,v,w,x and all finite records are retained.",
"Both F5 branches remain in the whole parent. F15 is contradicted only after the existing F5=6 conclusion guard is introduced.",
"The actual M-to-K growth and four subsequent nongrowing maps are supplied on the same canonical clocks, with original time lower bound derived internally.",
"All37 physical midpoint arguments are matched to exact retained facts or typed common-width transports.",
"Free M-back6 is not fixed. The common phase parameter is the actual backCarry M N 5.",
"The richer supplier cut equals the original matchedStop by the two first-non-nine certificates; no replacement witness or additional premise is introduced.",
"All eight exit families and both M phase alternatives survive, with strict cut<N-5 and the new all-parity midpoint bound.",
"Parent and physical supplier proofs are reused as source-reviewed dependencies. This report does not rerun their prior classifiers, certificates, or native work.",
"The public expanded audit has one full24 example and standard axiom queries; this is source inspection, not a kernel axiom-output claim.",
"All inputs and reviewer code are preserved before the two DATA executions through immutable Git blobs or authenticated Serotine checkpoints; computed Git identities do not assert remote Git creation.",
"No host/native/provider-original/controller/ref/main action or actual196 occurrence is claimed."
);
return {schema:"p196-independent-rich-exit-review-v1",status:"PASS_SOURCE_API_DATA_ONLY",module:"P196.Direct196Nongrowth.ActualElevenOlderThirdGroupThreeMatchedNineExit",endpoint,scope:{arguments:24,endpoints:1,native:0,old_supplier_replays:0},checks:checks.length,findings_count:findings.length,check_results:checks,findings,input_identities:input.pins,source:pin(B.current),audit:pin(B.audit),history:input.history,reused_authorities:input.reused_authorities,qualification:"The portable checker verifies the listed source/API/inverse obligations and inspected proof structure. Lean elaboration, compilation, replay, and full imported audit remain pending with the authorized executor."};
