return function review(I) {
 const H=new Function(I.utilities.hash)(), D=new Function("return "+I.utilities.declaration)();
 const A=I.selected,P=A.plan.data,PP=A.parent_plan.data,S=A.source.body,F=A.full.body,M=A.imported.body;
 const checks=[];const check=(label,ok,detail=null)=>checks.push({label,ok:!!ok,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const exact=(label,x)=>check(label,pinEq(H.pin(x.body),x.pin));
 for(const k of ["source","full","imported","plan","contract","parent_source","parent_plan","cell_actual","prior_art"])exact("complete identity "+k,A[k]);
 for(const [k,x] of Object.entries(A.references))exact("complete supplier identity "+k,x);
 for(const k of ["original_source","original_plan","original_contract","preentry_delta","foundation"])exact("retained identity "+k,I[k]);
 check("author input body literal",eq(JSON.parse(I.author_inputs.body),A));
 check("author input original Git",H.pin(I.author_inputs.body).git_blob===I.author_inputs.git_blob);
 check("source declaration count",Array.from(S.matchAll(/^(?:private )?theorem /gm)).length===3);
 check("source public count",Array.from(S.matchAll(/^theorem /gm)).length===1);
 check("no unchecked placeholders",!/\bsorry\b|\badmit\b|^axiom /m.test(S));
 const T=P.targets[0],ns=T.module.replace(/^P196\./,""),endpoint=ns+"."+A.contract.data.theorem;
 const decl=D(S,A.contract.data.theorem);
 const type=decl.slice(decl.indexOf(A.contract.data.theorem)+A.contract.data.theorem.length,decl.indexOf(":=")).trim();
 const auditType=F.slice(F.indexOf("example")+"example".length,F.indexOf(":=")).trim();
 check("literal public type to contract",norm(type)===norm(A.contract.data.complete_type));
 check("literal public type to full audit",norm(type)===norm(auditType));
 check("audit applies all original public arguments",F.includes(endpoint+" t n v d room small can head"));
 check("selected module import full",F.startsWith("import "+T.module+"\n"));
 check("selected module import imported",M.startsWith("import "+T.module+"\n"));
 const prints=x=>Array.from(x.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[1].trim());
 check("compile/replay/imported/full query contract 0/0/1/1",eq([prints(S).length,0,prints(M).length,prints(F).length],[0,0,1,1]));
 check("full exact query",eq(prints(F),[endpoint]));
 check("imported exact query",eq(prints(M),[endpoint]));
 check("target endpoint list",eq(T.theorem_endpoints,[endpoint])&&eq(T.definition_endpoints,[])&&T.full_theorem_count===1&&T.predicate_bodies===0);
 check("no public clock or port premise",/\(room : 7≤n\)/.test(type)&&/\(small : v≤4\)/.test(type)&&!/\(.*(?:carry|100≤|t≥|t ≥)/.test(type));
 const delta=JSON.parse(I.preentry_delta.body);
 check("preentry single exact forward",I.original_source.body.split(delta.edit.before).length===2&&I.original_source.body.replace(delta.edit.before,delta.edit.after)===S);
 check("preentry exact inverse",S.split(delta.edit.after).length===2&&S.replace(delta.edit.after,delta.edit.before)===I.original_source.body);
 check("preentry public type literal",norm(D(I.original_source.body,A.contract.data.theorem).split(":=")[0])===norm(decl.split(":=")[0]));
 check("preentry original no compiler failure",delta.status==="BOTH_SOURCES_UNENTERED"&&delta.native_actions===0);
 check("preentry only same-q width folding",delta.edit.after==="  change nextWidth q K=n at next\n  have width : K=n := by simpa [nextWidth,zero] using next");
 check("preentry audit pins literal",pinEq(delta.unchanged_audits[0],A.full.pin)&&pinEq(delta.unchanged_audits[1],A.imported.pin));
 check("selected parent f894 exact",pinEq(delta.parent_rebinding.selected,A.parent_source.pin));
 check("only one pending parent",Object.keys(P.pending_providers).length===1);
 check("parent pending row literal",eq(P.pending_providers[A.parent_source.body.match(/^namespace ([^\n]+)/m)[1].replace(/^/,"P196.")],PP.targets[0]));
 check("target remains source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 check("parent remains source-only",PP.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&PP.targets[0].object===null);
 check("one target",P.targets.length===1);
 check("124 inherited providers",Object.keys(P.providers).length===124);
 for(const [n,row] of Object.entries(P.providers)){
   check("literal inherited row "+n,eq(row,PP.providers[n]));
   check("literal inherited graph row "+n,eq(P.graph[n],PP.graph[n])&&eq(P.graph[n],row.imports));
 }
 const nodes={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))};
 const roots=new Set(P.standard_roots), names=Object.keys(nodes);
 check("126 graph nodes",names.length===126&&Object.keys(P.graph).length===126&&P.node_count===126);
 let edges=0,top=true,unknown=false;
 const order=P.topological_order,pos=new Map(order.map((x,i)=>[x,i]));
 for(const [n,deps] of Object.entries(P.graph)){
  check("declared import row "+n,eq(deps,nodes[n].imports));
  for(const d of deps){if(!roots.has(d)){edges++;if(!nodes[d])unknown=true;if(!(pos.get(d)<pos.get(n)))top=false;}}
 }
 check("194 project edges",edges===194&&P.project_import_edges===194);
 check("topological closure",!unknown&&top&&order.length===126&&new Set(order).size===126);
 const visited=new Set();function visit(n){if(roots.has(n)||visited.has(n))return;visited.add(n);for(const d of P.graph[n]||[])visit(d);}visit(T.module);
 check("all126 necessary target closure",visited.size===126&&P.minimal_target_closures[T.module].length===126&&P.minimal_target_closures[T.module].every(n=>visited.has(n)));
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)/gm)).flatMap(m=>m[1].trim().split(/\s+/));
 check("selected target import header",eq(imports(S),T.imports));
 check("pending parent import header",eq(imports(A.parent_source.body),PP.targets[0].imports));
 for(const [k,mod] of Object.entries(I.reference_modules)){
   check("used supplier row pin "+k,pinEq(A.references[k].pin,P.providers[mod].source));
   check("used supplier header "+k,eq(imports(A.references[k].body),P.providers[mod].imports));
 }
 check("foundation exact authority row",pinEq(I.foundation.pin,P.providers["P196.Foundations.LychrelDigitSums"].source));
 const parentNs="Direct196Overflow.BFiveNineTenFifteenFourSixth";
 const tenNs="Direct196Overflow.BTenEighteenZeroNineReturn";
 check("private parent namespace exact",A.parent_source.body.includes("namespace "+parentNs)&&S.includes("let space := \u0060"+parentNs));
 check("private Ten namespace exact",A.references.Ten.body.includes("namespace "+tenNs)&&S.includes("let space := \u0060"+tenNs));
 for(const x of I.whole_used_api_declarations){
   const src=x.key==="pending_parent"?A.parent_source.body:x.key==="Foundation"?I.foundation.body:A.references[x.key].body;
   check("whole consulted declaration "+x.key+"."+x.name,D(src,x.name)===x.body);
 }
 const required=[
 ["canonical source retained","actual_head_one_growing_predecessor t n d clock"],
 ["first predecessor actual map","reuse5910159Parent[previous_context] t n d (by omega) can"],
 ["first predecessor growing excluded","reuse5910159Parent[following_upper] q K 1 2 1 ad"],
 ["actual low row lower theorem","actual_one_seven_seven_eight_twelve_low_impossible"],
 ["same canonical t-1 invocation","(t-1) n (q 5) e room sixth canE source"],
 ["source low row exact","wordPrefix q 6=[1,7,7,8,12,q 5]"],
 ["sixth output bound","have sixth : q 5≤1"],
 ["sixth cell carry explicit","change carry q 6≤1 at lobit"],
 ["following lower fifth input","following_lower q K 5 5 (carry q (K-4))"],
 ["last bound uses actual fifth carry","q4 low5"],
 ["accepted lower bound selected","reverse.symm emitted).1"],
 ["source width derives rather than assumes","have width : K+1=n := by simpa [nextWidth,one] using next"]
 ];
 for(const [label,str] of required)check(label,S.includes(str));
 const expectedSteps=[
  [0,0,0,2,1,0,0],
  [1,0,0,14,7,0,0],
  [2,0,0,14,7,0,0],
  [3,0,0,17,8,1,0],
  [4,0,1,4,12,0,1]
 ];
 for(const [i,lo,hi,v,x,far,low] of expectedSteps){
  check("NG original ordered cell "+i,S.includes("reuse5910159Parent[ng_step] q n "+i+" "+lo+" "+hi+" "+v));
  check("NG same source coordinate "+i,S.includes("have q"+i+" : q "+i+"="+x));
  check("NG exact inverse tuple "+i,x===10*hi+Math.floor((v-lo)/2)&&far===(v-lo)%2&&low===hi);
 }
 const balances=[[1,1,6],[2,6,1],[3,1,7],[4,7,5]];
 for(const [i,a,b] of balances)check("interior balance "+i,new RegExp("q K "+i+" "+a+" "+b+"(?: |\\n)").test(S)&&b>=1&&b<=8);
 const C=A.cell_actual.data;
 check("existing cell evidence four retained rows",C.rows.length===4&&C.all_x_le_one===true&&C.native_actions===0);
 check("no repeated finite enumeration",I.limits.finite_scalar_enumeration_repeated===false);
 check("no accepted provider replay",I.limits.accepted_providers_replayed===0);
 return {schema:"p196-issue-frontier-5910159-cut-independent-peer-actual-v1",status:checks.every(x=>x.ok)?"PASS_SOURCE_API_PEER_NO_FINDING_SOURCE_ONLY_UNCOMPILED":"REVIEW_CHECK_FAILURE",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,stage_query_counts:[0,0,1,1],native_actions:0,kernel_claim:false};
};