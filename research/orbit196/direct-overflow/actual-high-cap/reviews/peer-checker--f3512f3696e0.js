return (function checkActualD(input,H){
 const checks=[];const test=(name,ok)=>checks.push({name,pass:!!ok});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const f=input.files,e=input.expected,s=f.source.body,p=JSON.parse(f.plan.body),target=p.targets[0],basis=JSON.parse(f.basis.body),ready=JSON.parse(f.ready.body);
 const highPlan=JSON.parse(f.highPlan.body),highModule="P196.Direct196Overflow.BHighCarryShortBlock",physicalModule="P196.Direct196Overflow.BSavedSevenPathEighthObstructions";
 const ct=JSON.parse(f.contracts.body),cache=JSON.parse(f.cacheBinding.body);
 function header(body,name){const token="theorem "+name;const at=body.indexOf(token);if(at<0)return null;return body.slice(at+token.length,body.indexOf(":=",at+token.length)).trim();}
 function binderNames(h){const groups=[];let depth=0,start=0;for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth===0)start=i+1;depth++;}if(h[i]===")"){depth--;if(depth===0)groups.push(h.slice(start,i));}}return groups.filter(x=>x.includes(":")).flatMap(x=>x.slice(0,x.indexOf(":")).trim().split(/\s+/));}
 for(const [name,v] of Object.entries(f))test("whole input identity "+name,eq(H.pin(v.body),v.pin));
 for(const [field,file] of [["source","source"],["audit","full"],["imported_audit","imported"]])test("target "+field+" pin",eq(target[field],f[file].pin));
 test("target module exact",target.module===e.module);
 test("selected full contract count",ct.public.length===2&&target.contracts.length===2);
 for(let i=0;i<e.public.length;i++){
   const c=e.public[i],name=e.space+"."+c.leaf;
   test("source full public header "+i,header(s,c.leaf)===c.header);
   test("external contract full header "+i,ct.public[i].header===c.header&&ct.public[i].name===name);
   test("plan full public header "+i,target.contracts[i].header===c.header&&target.contracts[i].name===name);
   test("independent caller argument parse "+i,eq(binderNames(c.header),c.args));
   test("full contract arguments "+i,ct.public[i].arguments===c.args.join(" ")&&target.contracts[i].arguments===c.args.join(" "));
 }
 let fullExpected="import "+e.module+"\nopen Lychrel196 DecimalDigits FoldedDecimal SevenColumn SevenColumnProjection\nset_option autoImplicit false\n";
 for(const c of e.public)fullExpected+="example "+c.header+" :=\n  "+e.space+"."+c.leaf+(c.args.length?" "+c.args.join(" "):"")+"\n";
 for(const c of e.public)fullExpected+="#print axioms "+e.space+"."+c.leaf+"\n";
 test("entire literal full audit",f.full.body===fullExpected);
 let importedExpected="import "+e.module+"\n";for(const c of e.public)importedExpected+="#check "+e.space+"."+c.leaf+"\n";for(const c of e.public)importedExpected+="#print axioms "+e.space+"."+c.leaf+"\n";
 test("entire imported audit",f.imported.body===importedExpected);
 test("two public theorem names only",eq([...s.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),e.public.map(x=>x.leaf)));
 test("one new private helper only",eq([...s.matchAll(/^private theorem\s+(\S+)/gm)].map(x=>x[1]),["previous_with_fast_head"]));
 test("complete predecessor helper type",header(s,"previous_with_fast_head")===e.previous_header);
 test("no new definition",!/^(?:def|abbrev|structure|class)\s/m.test(s));
 test("no proof escape or native decision",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s));
 test("source namespace exact",s.includes("namespace "+e.space+"\n")&&s.endsWith("end "+e.space+"\n"));
 test("source query names exact",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),e.public.map(x=>x.leaf)));
 test("query contract 2/0/4/2",eq(ct.events,[2,0,4,2])&&eq(target.source_stage_query_contract,[2,0,4,2]));
 test("target two theorem zero predicate count",target.full_theorem_count===2&&target.predicate_bodies===0);
 test("target exact query names",eq(target.query_names,e.public.map(x=>e.space+"."+x.leaf)));
 test("literal proof uses three standard decide obligations",s.includes("  constructor\n  · decide\n  constructor <;> decide\n"));
 test("unbounded source heartbeat is local to certificate",s.includes("set_option maxHeartbeats 0 in\n/-- Exact whole lists copied from the already saved raw cache records. -/\ntheorem cached_high_block_rows"));
 const statements=e.cached_pairs.map(x=>"fastPrefixPredecessors "+JSON.stringify(x.word)+"="+JSON.stringify(x.all));
 const flat=e.public[0].header.replace(/\s+/g,"");
 for(let i=0;i<3;i++){
   const v=e.cached_pairs[i],raw=JSON.parse(f[v.file].body),hits=raw.added.filter(r=>eq(r.word,v.word));
   test("original saved raw row unique "+i,hits.length===1);
   test("source literal equality "+i,flat.includes(statements[i].replace(/\s+/g,"")));
   test("original whole unfiltered list "+i,hits.length===1&&eq(hits[0].all,v.all));
   test("unfiltered arity "+i,hits.length===1&&hits[0].all.length===[1,1,2][i]);
   const cb=cache.complete_cached_raw_rows[i];
   test("cache binding exact original row "+i,hits.length===1&&eq(cb.row,hits[0]));
   test("cache binding exact original origin "+i,cb.origin===f[v.file].pin.git_blob);
   test("not a filtered list substitution "+i,hits.length===1&&eq(hits[0].edges,v.all)&&hits[0].blocked.length===0);
 }
 test("literal third list keeps both variants",e.cached_pairs[2].all.length===2&&eq(e.cached_pairs[2].all,[e.rows.C0,e.rows.C1]));
 for(const a of e.apis)test("exact defining API "+a.name,header(f[a.file].body,a.name)===a.header);
 test("actual width function exact",f.foundation.body.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
 test("private prefix name module exact",s.includes("let supplier := `P196.Direct196Overflow.ZeroGapASecondActual"));
 test("private prefix namespace exact",s.includes("let space := `Direct196Overflow.ZeroGapASecondActual"));
 test("private prefix ordinary name access",s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 test("only one prefix helper accessor",eq([...s.matchAll(/reuseHighActual\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]),["prefix_congr"]));
 test("private source pin matches accepted provider",ct.private_reuse.source===f.originalPrevious.pin.git_blob&&p.providers[ct.private_reuse.supplier].source.git_blob===ct.private_reuse.source);
 const clauses=[
 ["original same canonical predecessor","Direct196Overflow.ZeroGapASecondActual.previous_columns t n d clock can"],
 ["retain exact source function","let q := columnSum e K"],
 ["derive source admissibility","have ad : Admissible K q := canonical_admissible _ _ _ canE"],
 ["same next-width equality","change nextWidth q K=n at next"],
 ["width upper from original step","have upper : nextWidth q K≤K+1 := by\n    unfold nextWidth\n    split <;> omega"],
 ["source prefix width","have roomK : 7≤K := by omega"],
 ["same full map prefix transport","reuseHighActual[prefix_congr] (nextColumns q K) (columnSum d n)\n      n 7 (by omega) maps"],
 ["ordinary semantic membership","actual_mem_prefixPredecessors q K 7 ad (by decide) roomK"],
 ["rewrite only actual output prefix","rw [image] at ordinary"],
 ["membership iff correct direction","fastPrefixPredecessors_mem_iff.mpr ordinary"],
 ["retain all helper witnesses","exact ⟨e,K,canE,by omega,roomK,ad,member,⟨next,maps⟩⟩"],
 ["first actual clock and row","previous_with_fast_head t n d [4,18,5,12,5,12,7]\n      (by omega) (by omega) can head"],
 ["first whole-list equality","rw [cached_high_block_rows.1] at memberA"],
 ["first singleton same witness","List.mem_singleton.mp memberA"],
 ["first derived width nine","have roomA : 9≤nA := by omega"],
 ["second actual clock and row","previous_with_fast_head (t-1) nA a [2,9,2,16,2,6,3]\n      (by omega) (by omega) canA headA"],
 ["second whole-list equality","rw [cached_high_block_rows.2.1] at memberB"],
 ["second singleton same witness","List.mem_singleton.mp memberB"],
 ["second derived width eight","have roomB : 8≤nB := by omega"],
 ["third actual clock and row","previous_with_fast_head ((t-1)-1) nB b [1,4,11,7,11,2,11]\n      (by omega) roomB canB headB"],
 ["third whole-list equality","rw [cached_high_block_rows.2.2] at memberC"],
 ["original current row constructor","⟨by omega,canonical_admissible _ _ _ can,head⟩"],
 ["same A row constructor","⟨sevenA,adA,headA⟩"],
 ["same B row constructor","⟨sevenB,adB,headB⟩"],
 ["exhaust exact two-member list","rcases List.mem_cons.mp memberC with headC | lastC"],
 ["same C row constructor","⟨sevenC,adC,headC⟩"],
 ["last member equality","List.mem_singleton.mp lastC"]
 ];
 for(const [label,q] of clauses)test(label,s.includes(q));
 const callTail="(columnSum d n) (columnSum a nA) (columnSum b nB) (columnSum c nC)\n      n nA nB nC rowD rowA rowB rowC stepA stepB stepC";
 for(const bit of [0,1])test("exact same sixteen-argument physical call "+bit,s.includes("exact high_carry_three_edges_impossible ⟨"+bit+",by decide⟩\n      "+callTail));
 test("exactly two physical calls",s.split("exact high_carry_three_edges_impossible").length-1===2);
 test("public time guard retained",e.public[1].header.includes("(clock : 3≤t)"));
 test("public width guard retained",e.public[1].header.includes("(room : 10≤n)"));
 test("no unguarded actual-time claim",!e.public[1].header.includes("∀")&&eq(binderNames(e.public[1].header),["t","n","d","clock","room","can","head"]));
 test("no invariant or filtering operation in new source",!/\.(?:filter|filterMap)\b|\b(?:fset|BadHeads)\b/.test(s));
 const highPeer=JSON.parse(f.highPeer.body);
 test("closed physical source peer reused",highPeer.review==="INDEPENDENT_SOURCE_API_REVIEW_CLOSED"&&highPeer.failures===0&&highPeer.selected.source.git_blob===f.highSource.pin.git_blob);
 test("pending high row literal",eq(p.pending_providers[highModule],highPlan.targets[0]));
 test("pending repaired physical row literal",eq(p.pending_providers[physicalModule],highPlan.pending_providers[physicalModule]));
 test("only these two pending modules",eq(Object.keys(p.pending_providers).sort(),[highModule,physicalModule].sort()));
 test("corrected private supplier source selected",p.pending_providers[physicalModule].source.git_blob===f.physicalSource.pin.git_blob);
 test("failed original not selected",Object.values(p.pending_providers).every(r=>r.source.git_blob!=="6e41de9087d5230af6a14d3e708322ef6a578664"));
 test("all selected pending objects null",Object.values(p.pending_providers).every(r=>r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED"));
 test("target object null and uncompiled",target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED"&&p.status==="SOURCE_ONLY_UNCOMPILED");
 for(const [field,file] of [["original_provider_basis","basis"],["high_physical_plan","highPlan"],["raw_cache_binding","cacheBinding"],["corrected_physical_supplier_plan","physicalPlan"],["high_physical_contract","highContracts"]])test("exact plan parent "+field,eq(p.parents[field],f[file].pin));
 test("83 original provider rows",Object.keys(p.providers).length===83&&p.provider_count===83);
 const readyRows=new Map(ready.restored_accepted_objects.map(x=>[x.module,x]));
 const readyFiles=new Map(ready.context_files.map(x=>[x.path,x]));
 test("READY exact original 125 records",ready.provider_count===125&&readyRows.size===125);
 for(const [mod,row] of Object.entries(p.providers)){
   const r=readyRows.get(mod),mp=mod.replaceAll(".","/"),sp="work/source/"+mp+".lean",op="work/objects/"+mp+".olean",sf=readyFiles.get(sp),of=readyFiles.get(op);
   test("literal original provider row "+mod,eq(row,basis.providers[mod]));
   test("literal original dependency row "+mod,eq(p.graph[mod],basis.graph[mod]));
   test("READY source identity "+mod,!!r&&r.source_git_blob===row.source.git_blob&&r.source_identity.bytes===row.source.bytes&&r.source_identity.sha256===row.source.sha256);
   test("READY object identity "+mod,!!r&&r.object_git_blob===row.object.git_blob&&r.bytes===row.object.bytes&&r.sha256===row.object.sha256);
   test("READY context source pin "+mod,!!sf&&sf.git_blob===row.source.git_blob&&sf.bytes===row.source.bytes&&sf.sha256===row.source.sha256);
   test("READY context object pin "+mod,!!of&&of.git_blob===row.object.git_blob&&of.bytes===row.object.bytes&&of.sha256===row.object.sha256);
   test("READY exact source path "+mod,!!r&&r.source_path===ready.context+"/"+sp);
   test("READY exact object path "+mod,!!r&&r.object_path===ready.context+"/"+op);
   test("READY permissions and no replay "+mod,!!r&&!!sf&&!!of&&sf.permissions===r.source_identity.permissions&&of.permissions===r.permissions&&r.provider_compilation_or_replay===false);
 }
 test("high three provider overlap literal",Object.entries(highPlan.providers).every(([m,r])=>eq(r,p.providers[m])));
 for(const [mod,row] of Object.entries(p.pending_providers))test("pending source graph "+mod,eq(p.graph[mod],row.imports));
 test("target source graph",eq(p.graph[e.module],target.imports));
 test("target full source import header",eq([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),target.imports));
 const own={originalPrevious:"P196.Direct196Overflow.ZeroGapASecondActual",originalFast:"P196.Agent104P620Witness.FastInverse",originalActual:"P196.Agent104P620Witness.ActualPrefix",foundation:"P196.Foundations.LychrelDigitSums"};
 for(const [file,mod] of Object.entries(own)){
   test("original defining source pin "+mod,["bytes","sha256","git_blob"].every(k=>p.providers[mod].source[k]===f[file].pin[k]));
   test("defining source imports "+mod,eq([...f[file].body.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),p.graph[mod]));
 }
 const all=[...Object.keys(p.providers),...Object.keys(p.pending_providers),e.module],roots=new Set(p.standard_roots),order=new Map(p.topological_order.map((x,i)=>[x,i]));
 test("complete 86-node graph",all.length===86&&p.node_count===86&&Object.keys(p.graph).length===86&&order.size===86);
 test("standard root coverage",roots.has("Lean")&&roots.has("Std"));
 let edges=0;for(const [mod,deps] of Object.entries(p.graph))for(const d of deps)if(!roots.has(d)){edges++;test("topological edge "+d+" -> "+mod,order.has(d)&&order.get(d)<order.get(mod));}
 test("149 project edges",edges===149&&p.project_import_edges===149);
 const reach=new Set();function visit(n){if(roots.has(n)||reach.has(n))return;reach.add(n);for(const d of p.graph[n]||[])visit(d);}visit(e.module);
 test("all 86 reachable",reach.size===86&&p.reachable_node_count===86&&all.every(n=>reach.has(n)));
 test("zero prohibited actions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.inverse_evaluations===0);
 return{schema:"p196-actual-high-block-independent-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_COMPARISONS":"SOURCE_API_COMPARISON_FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,selected:input.selection,counts:{original_pairs:83,pending:2,nodes:86,project_edges:149,new_literal_rows:3},execution:{text_and_metadata_only:true,native:0,lean:0,python:0,inverse_evaluations:0,scalar_replays:0,provider_replays:0,object_acquisitions:0}};
});
