const checkMetadata = function(input,pin){
 const checks=[];const need=(v,label,details=null)=>checks.push({label,pass:!!v,...(details===null?{}:{details})});
 const P=JSON.parse(input.plan),O=JSON.parse(input.parent_plan),T=P.targets[0];
 const mod="P196.Direct196Overflow.BFourNineFifteenOneNongrowing";
 need(P.accepted_provider_count===136&&P.pending_provider_count===0&&P.target_count===1&&P.node_count===137,"exact136/0/1/137");
 need(T.module===mod,"target module");
 need(JSON.stringify(T.source)===JSON.stringify(pin(input.source)),"complete source identity");
 need(JSON.stringify(T.audit)===JSON.stringify(pin(input.audit)),"complete audit identity");
 need(JSON.stringify(P.literal_parent_plan)===JSON.stringify(pin(input.parent_plan)),"complete parent plan identity");
 need(Object.keys(P.pending_providers).length===0,"no pending imported supplier");
 need(JSON.stringify(Object.keys(P.providers).sort())===JSON.stringify(Object.keys(O.providers).sort()),"exact136 provider key set");
 for(const[m,row]of Object.entries(P.providers)){
  need(JSON.stringify(row)===JSON.stringify(O.providers[m]),"whole literal provider row:"+m);
  need(row.module===m,"module key:"+m);
  for(const k of["source","object"])need(row[k]&&row[k].bytes>0&&/^[0-9a-f]{64}$/.test(row[k].sha256)&&/^[0-9a-f]{40}$/.test(row[k].git_blob),"retained "+k+" tuple:"+m);
  need(JSON.stringify(P.graph[m])===JSON.stringify(row.imports.filter(x=>x.startsWith("P196."))),"provider metadata graph:"+m);
 }
 const imp=Array.from(input.source.matchAll(/^import ([^\r\n]+)$/gm),m=>m[1]);
 need(JSON.stringify(imp)===JSON.stringify(T.imports),"actual target imports equal plan");
 need(JSON.stringify(imp)===JSON.stringify(["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenPZeroAOneNineNineEleven"]),"exact direct import selection");
 need(JSON.stringify(P.graph[mod])===JSON.stringify(imp.filter(x=>x.startsWith("P196."))),"target graph");
 const visited=new Set(),active=new Set(),order=[];let error=null;
 function visit(m){if(visited.has(m))return;if(active.has(m))throw Error("cycle:"+m);if(!P.graph[m])throw Error("missing:"+m);active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);visited.add(m);order.push(m);}
 try{visit(mod);}catch(e){error=String(e);}
 need(error===null,"closed acyclic actual metadata graph",error);
 need(visited.size===137&&Object.keys(P.graph).length===137,"all and only137 reachable nodes");
 need(Object.values(P.graph).reduce((n,a)=>n+a.length,0)===208&&P.project_import_edges===208,"208 exact project edges");
 need(JSON.stringify(order)===JSON.stringify(P.topological_order),"exact dependency-first topological order");
 need(P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0,"no native/proof replay/object action");
 return checks;
};
const checkContracts = function(input,pin){
 const checks=[];const need=(v,label,details=null)=>checks.push({label,pass:!!v,...(details===null?{}:{details})});
 const s=input.source,a=input.audit,o=input.original_source,P=JSON.parse(input.plan),D=JSON.parse(input.donor_bindings),T=P.targets[0],ns="Direct196Overflow.BFourNineFifteenOneNongrowing";
 const names=["actual_thirteen_five_nine_eleven_impossible","actual_four_nine_fifteen_one_nongrowing_history"];
 const types=[
 "\n    (t L : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d L)\n    (head : wordPrefix (columnSum d L) 4=[13,5,9,11]) : False",
 "\n    (t L : Nat) (d : Nat → Nat) (room : 6≤L)\n    (can : Canonical (orbit 196 t) d L)\n    (head : wordPrefix (columnSum d L) 4=[4,9,15,1]) :\n    ∃ x K, Canonical (orbit 196 (t-1)) x K ∧ K=L ∧\n      nextWidth (columnSum x K) K=L ∧\n      (∀ i, i<L → nextColumns (columnSum x K) K i=columnSum d L i) ∧\n      carry (columnSum x K) K=0 ∧\n      NoOverflow [4,9,15,1] (wordPrefix (columnSum x K) 4) 0 0"];
 need(T.full_theorem_count===2&&T.definition_count===0&&T.definition_endpoints.length===0,"full2/zero public predicates");
 need(JSON.stringify(T.theorem_endpoints)===JSON.stringify(names.map(n=>ns+"."+n)),"exact complete endpoint list");
 need((s.match(/^theorem /gm)||[]).length===2&&(s.match(/^private theorem /gm)||[]).length===7,"two public/seven target-specific private declarations");
 need((a.match(/^example\b/gm)||[]).length===2&&(a.match(/^#print axioms /gm)||[]).length===2,"full2 audit and two axiom prints");
 for(let i=0;i<2;i++){const mark="theorem "+names[i],begin=s.indexOf(mark)+mark.length,end=s.indexOf(" := by",begin);need(s.slice(begin,end)===types[i],"complete public type:"+names[i]);need(a.includes("example"+types[i]+" := by"),"complete expanded audit type:"+names[i]);need(a.includes("#print axioms "+ns+"."+names[i]),"full axiom endpoint:"+names[i]);need(s.includes("#print axioms "+names[i]),"source endpoint:"+names[i]);}
 need(a.startsWith("import P196."+ns+"\n")&&a.includes("open _root_."+ns),"audit exact target import and namespace");
 for(const opt of["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 1000000"])need(s.includes(opt)&&a.includes(opt),"source/audit option:"+opt);
 need(!/^\s*(?:noncomputable\s+)?(?:def|abbrev|axiom|opaque|constant)\s/m.test(s),"no new public definitions/custom axioms");
 need(!/\b(?:sorry|admit|native_decide|unsafe|implemented_by|axiom|by_contra)\b/.test(s.replace(/^#print axioms .*$/gm,"")),"no forbidden admission/native_decide/unsafe/by_contra");
 const delta=JSON.parse(input.author_delta),r=delta.exact_replacements[0];
 need(delta.exact_replacements.length===1&&o.split(r.old).length===2&&s.split(r.new).length===2,"single author proof-order replacement");
 need(o.replace(r.old,r.new)===s,"whole forward author edit");
 need(s.replace(r.new,r.old)===o,"whole inverse original restore");
 need(JSON.stringify(delta.original)===JSON.stringify(pin(o))&&JSON.stringify(delta.selected)===JSON.stringify(pin(s)),"author full old/new identity");
 need(s.slice(s.indexOf("/-- Actual135911"))===o.slice(o.indexOf("/-- Actual135911")),"public suffix literal");
 for(const d of D.donors){const raw=input.donor_sources[d.key];need(typeof raw==="string"&&JSON.stringify(pin(raw))===JSON.stringify(d.source),"whole actual donor source:"+d.key);need(JSON.stringify(d.provider_record)===JSON.stringify(P.providers[d.module]),"whole donor authority row:"+d.key);need(raw.includes("namespace "+d.namespace),"exact donor namespace:"+d.key);for(const n of d.private_symbols)need(new RegExp("private (?:theorem|def) "+n+"\\b").test(raw),"actual private declaration:"+n);for(const n of d.public_symbols)need(new RegExp("(?:^|\\n)theorem "+n+"(?:\\s|\\()").test(raw),"actual public declaration:"+n);}
 need(s.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"),"official private alias construction");
 for(const[module,space]of[["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],["P196.Actual196TwoFourteenPZeroAOneNineNineEleven","Actual196TwoFourteenPZeroAOne"]])need(s.includes("let supplier := "+String.fromCharCode(96)+module)&&s.includes("let space := "+String.fromCharCode(96)+space),"exact private defining module/namespace:"+module);
 need(s.includes("actual_one_large_impossible (((t-1)-1)-1) K k"),"reuse accepted terminal");
 need(s.includes("actual_width_four_positive (((t-1)-1)-1) K k (by omega) canK"),"positive final clock from SAME final canonical row");
 need(input.donor_sources.Slice01.includes("(hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t"),"actual clock supplier ownwidth4");
 need(s.includes("have roomK : 5≤K := by omega"),"own final width5");
 need(s.includes("ng_one_one_nine (q 2)")&&!/ng_old_inverse[^\n]*9/.test(s),"neutral9 direct actual ports; no forbidden inverse");
 need(s.includes("exact ⟨x,K,canX,same,width,maps,zero,"),"return original SAME x/K/maps");
 need(!s.includes("actual_two_four_seventeen"),"no overlap with Root NG fifth exclusion");
 return checks;
};
const checkArithmetic = function(){
 const checks=[];const need=(v,label,details=null)=>checks.push({label,pass:!!v,...(details===null?{}:{details})});
 let ngTests=0,gTests=0;
 function ng(word){let states=[{q:[],low:[0],far:[0]}];for(const y of word){const next=[];for(const s of states)for(let x=0;x<=18;x++)for(let b=0;b<2;b++){ngTests++;const lo=s.low.at(-1),hi=s.far.at(-1),a=Math.floor((x+lo)/10);if(Math.floor((x+b)/10)===hi&&(x+lo)%10+(x+b)%10===y)next.push({q:[...s.q,x],low:[...s.low,a],far:[...s.far,b]});}states=next;}return states;}
 function growing(word){const first=word[0]+9;let states=[{q:[first],low:[0,Math.floor(first/10)],far:[1]}];for(const y of word.slice(1)){const next=[];for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){gTests++;const prev=s.q.at(-1),lo=s.low.at(-1),hi=s.far.at(-1);if(Math.floor((prev+z)/10)===hi&&(x+lo)%10+(prev+z)%10===y)next.push({q:[...s.q,x],low:[...s.low,Math.floor((x+lo)/10)],far:[...s.far,z]});}states=next;}return states.flatMap(s=>[0,1].filter(z=>Math.floor((s.q.at(-1)+z)/10)===s.far.at(-1)).map(z=>({...s,far:[...s.far,z]})));}
 const ngInputs=[[13,5,9,11],[6,12,14,5],[3,6,7,2]],expectedNG=[
 [{q:[6,12,14,5],low:[0,0,1,1,0],far:[0,1,1,0,0]}],
 [{q:[3,6,7,2],low:[0,0,0,0,0],far:[0,0,0,0,1]}],
 [{q:[1,13,3,1],low:[0,0,1,0,0],far:[0,1,0,0,0]}]];
 const ngRows=ngInputs.map(ng);ngRows.forEach((v,i)=>need(JSON.stringify(v)===JSON.stringify(expectedNG[i]),"exact NG profiles:"+ngInputs[i].join(","),v));
 const gInputs=[[4,9,15,1],[6,12,14,5],[3,6,7,2],[1,13,3,1]],gRows=gInputs.map(growing);
 need(JSON.stringify(gRows[0])===JSON.stringify([
 {q:[13,5,9,11],low:[0,1,0,0,1],far:[1,0,1,1,0]},
 {q:[13,5,9,11],low:[0,1,0,0,1],far:[1,0,1,1,1]}]),"exact growing X; both final far bits retained",gRows[0]);
 for(let i=1;i<gRows.length;i++)need(gRows[i].length===0,"G local impossible:"+gInputs[i].join(","),gRows[i]);
 const neutral=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)if(a===Math.floor((x+1)/10)&&1===Math.floor((x+b)/10)&&9+10*(a+1)===2*x+1+b)neutral.push({x,a,b});
 need(JSON.stringify(neutral)===JSON.stringify([{x:14,a:1,b:0}]),"NgCell1/1/9 exact unique source/cuts",neutral);
 need(13!==9&&5!==9,"Z width3/4 reflection conflict");need(5>=4&&5>=3,"final ownwidth supports clock/terminal");need(8>5+1&&4>2+1,"H/J growing lower-bound contradictions");
 return{checks,data:{domains:{source_coefficient:[0,18],ports:[0,1]},ng_candidate_tests:ngTests,growing_candidate_tests:gTests,ng_inputs:ngInputs,ng_profiles:ngRows,growing_inputs:gInputs,growing_profiles:gRows,neutral_nine:neutral,qualification:"These exhaust necessary local original carry/emission equations. No physical lift or actual orbit occurrence is claimed."}};
};
return function(input,pin){
 const a=checkArithmetic(),checks=[...checkMetadata(input,pin),...checkContracts(input,pin),...a.checks],failed=checks.filter(x=>!x.pass);
 return{schema:"p196.four_nine_fifteen_one.author_checks.v1",status:failed.length?"AUTHOR_CHECK_FAILED":"PASS_AUTHOR_CHECKS_SOURCE_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,arithmetic:a.data,scope:{full_theorems:2,public_predicates:0,axiom_endpoints:2,accepted_providers:136,pending_providers:0,nodes:137,project_import_edges:208},execution:{runtime:"pure JavaScript V8",native_actions:0,host_actions:0,object_reads:0,accepted_provider_replays:0,accepted_provider_rebuilds:0,ref_actions:0},inputs:Object.fromEntries(Object.entries(input).filter(([k])=>k!=="donor_sources").map(([k,v])=>[k,pin(v)])),donor_inputs:Object.fromEntries(Object.entries(input.donor_sources).map(([k,v])=>[k,pin(v)]))};
};
