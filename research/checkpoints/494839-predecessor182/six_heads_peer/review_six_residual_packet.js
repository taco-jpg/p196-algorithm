function reviewSixResidualPacket(files,index,api,sourceIndex,H) {
"use strict";
const checks=[];
const ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Object.assign(new Error(id),{partial_checks:checks});};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const byPath=new Map(files.map(x=>[x.path,x]));
const read=p=>{const f=byPath.get(p);if(!f)throw new Error("MISSING:"+p);return f;};
const json=p=>JSON.parse(read(p).text);
const own=name=>{const d=api.own.filter(x=>x.name===name);ck("own unique "+name,d.length===1);return d[0];};
const called=name=>{const d=api.called.filter(x=>x.name===name);ck("called unique "+name,d.length===1);return d[0];};
const compareRow=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
const sortedRows=xs=>xs.slice().sort(compareRow);
const pairKey=x=>x[0]+":"+x[1];
const pairSort=xs=>xs.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
const setPairs=xs=>pairSort([...new Map(xs.map(x=>[pairKey(x),x])).values()]);
const namespaced=(text,at)=>{
  const stack=[];
  for(const line of text.slice(0,at).split("\n")){
    const ns=/^namespace\s+(\S+)/.exec(line);
    if(ns)stack.push(ns[1]);
    else if(/^end(?:\s+\S+)?\s*$/.test(line)&&stack.length)stack.pop();
  }
  return stack.join(".");
};
ck("47 original paths",files.length===47&&index.files.length===47&&byPath.size===47);
for(const f of index.files){
 const actual=read(f.path),pin=H.pin(actual.text);
 ck("full file "+f.path,pinEq(pin,f),{pin,read_origin:actual.review_read});
}
ck("exact declaration counts",api.own.length===81&&api.called.length===34);
const apiChecks=[];
for(const [kind,records] of [["own",api.own],["called",api.called]]){
 for(const d of records){
  const source=read(d.source_file),start=source.text.indexOf(d.full);
  ck(kind+" reconstruction "+d.qualified_name,d.type+d.separator+d.body===d.full);
  ck(kind+" source pin "+d.qualified_name,pinEq(H.pin(source.text),d.source));
  ck(kind+" full pin "+d.qualified_name,pinEq(H.pin(d.full),d.full_pin));
  ck(kind+" type pin "+d.qualified_name,pinEq(H.pin(d.type),d.type_pin));
  ck(kind+" body pin "+d.qualified_name,pinEq(H.pin(d.body),d.body_pin));
  const interval=start>=0&&source.text.indexOf(d.full,start+d.full.length)<0
    &&H.utf8(source.text.slice(0,start)).length===d.start_byte
    &&H.utf8(source.text.slice(0,start+d.full.length)).length===d.end_byte;
  ck(kind+" full UTF8 interval "+d.qualified_name,interval);
  ck(kind+" namespace "+d.qualified_name,namespaced(source.text,start)+"."+d.name===d.qualified_name);
  if(d.name==="norm")ck("equation norm signature",d.type==="def norm : List Nat → Nat → List Nat × Nat"&&d.body.trimStart().startsWith("| [], c =>"));
  apiChecks.push({kind,...d});
 }
}
const subjectFiles=files.filter(f=>f.path.startsWith("source/")&&f.path.endsWith(".lean.txt"));
ck("eleven complete source texts",subjectFiles.length===11&&sourceIndex.sources.length===11);
let prints=0,headers=0;
for(const f of subjectFiles){
 const meta=sourceIndex.sources.find(x=>x.path===f.path);
 ck("source index "+f.path,!!meta&&pinEq(H.pin(f.text),meta));
 const declNames=[...f.text.matchAll(/^(?:private\s+)?(?:def|theorem|abbrev|inductive|structure)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 const records=api.own.filter(x=>x.source_file===f.path);
 ck("complete own header list "+f.path,eq(declNames,records.map(x=>x.name)));
 const imps=[...f.text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 ck("all import statements "+f.path,eq(imps,meta.imports));
 const p=[...f.text.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 ck("all print endpoints "+f.path,p.every(n=>records.some(x=>x.name===n&&x.kind==="theorem")));
 ck("no placeholder or evaluator command "+f.path,!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s|^#eval\s/m.test(f.text));
 ck("no unescaped reserved local cases "+f.path,!/\bhave cases\s*:|\brcases cases\b/.test(f.text));
 headers+=declNames.length;prints+=p.length;
}
ck("81 complete headers and53 prints",headers===81&&prints===53);
const input=json("INPUTS.json"),r=json("execution01/RESULT_DATA.json"),execution=json("execution01/EXECUTION.json"),consumed=json("execution01/CONSUMED.json");
ck("original input pin",pinEq(H.pin(read("INPUTS.json").text),execution.input));
ck("original evaluator pin",pinEq(H.pin(read("six_heads_through27.js").text),execution.evaluator));
ck("original result pin",pinEq(H.pin(read("execution01/RESULT_DATA.json").text),execution.result));
ck("consumed activation pin",pinEq(H.pin(read("execution01/CONSUMED.json").text),execution.consumed));
ck("complete original single invocation",execution.status==="COMPLETE"&&execution.invocation_count===1&&execution.Lean_invocations===0&&execution.old_attempt_retries===0);
ck("retained timing and byte caps",execution.observed_ms<=15000&&execution.evaluator_ms<=15000&&H.pin(read("execution01/RESULT_DATA.json").text).bytes<=1048576);
ck("fixed original phases and scope",input.source_phase===22&&input.terminal_phase===27&&input.seeds.length===6&&r.scope.initial_contexts===48&&eq(r.scope.inlets,[0,1]));
ck("all original code alternatives",input.seeds.every((s,i)=>s.id===i&&eq(s.codes,[0,1,2,3,4,5,6,7])));
const seedRows=JSON.parse(own("seedRows").body.trim());
const oldHeads=JSON.parse(called("residualHeads").body.trim());
const leftRows=JSON.parse(called("leftRows").body.trim());
ck("original six head literals",eq(seedRows,input.seeds.map(x=>x.prefix))&&eq(seedRows,oldHeads));
ck("full Spec leftRows input",eq(input.left_rows,leftRows));
ck("original target27 prefix",eq(input.target27_prefix,[14,13,6,4,6,5,2]));
const correction=json("history/LOCAL_NAME_CORRECTION.json");
for(const d of correction.sources){
 const f=subjectFiles.find(x=>x.path.endsWith("/"+d.name+".lean.txt"));
 const old=d.before.text,expected=old.replaceAll("have cases :","have hi_cases :").replaceAll("rcases cases with","rcases hi_cases with");
 ck("whole historical source "+d.name,pinEq(H.pin(old),d.before.pin));
 ck("whole local-name correction "+d.name,!!f&&f.text===expected&&pinEq(H.pin(f.text),d.after));
}
ck("whole generator name correction",read("generate_finite.js").text===correction.generator_before.text.replaceAll("have cases :","have hi_cases :").replaceAll("rcases cases with","rcases hi_cases with"));
ck("generator prior pin",pinEq(H.pin(correction.generator_before.text),correction.generator_before.pin));
const nodeMap=new Map(r.nodes.map(n=>[n.id,n])),edgeMap=new Map(r.edges.map(e=>[e.id,e]));
ck("thirty physical node ids",r.nodes.length===30&&nodeMap.size===30&&r.nodes.every((n,i)=>n.id===i));
ck("fortyeight recorded bit ids",r.edges.length===48&&edgeMap.size===48&&r.edges.every((e,i)=>e.id===i));
ck("physical row identity unique",new Set(r.nodes.map(n=>n.phase+"|"+JSON.stringify(n.prefix))).size===30);
for(const n of r.nodes){
 ck("node phase/depth/bounds "+n.id,n.phase>=22&&n.phase<=27&&n.prefix.length===(n.phase<=24?13:12)&&n.prefix.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
 ck("node complete paired contexts "+n.id,eq(n.contexts,setPairs(n.contexts))&&n.contexts.every(x=>x.length===2&&Number.isInteger(x[0])&&x[0]>=0&&x[0]<6&&Number.isInteger(x[1])&&x[1]>=0&&x[1]<8));
 if(n.phase===22)ck("all initial paired contexts "+n.id,eq(n.prefix,seedRows[n.id])&&eq(n.contexts,Array.from({length:8},(_,c)=>[n.id,c])));
 const es=r.edges.filter(e=>e.source_id===n.id);
 ck("both bits or final boundary "+n.id,n.phase===27?es.length===0:es.length===2&&eq(es.map(e=>e.eta).sort(),[0,1]));
}
for(let s=22;s<=27;s++){
 const layer=r.layers.find(x=>x.phase===s);
 ck("exact stored layer "+s,!!layer&&eq(layer.node_ids,r.nodes.filter(n=>n.phase===s).map(n=>n.id)));
}
const branchChecks=[];
for(const e of r.edges){
 const n=nodeMap.get(e.source_id),target=e.target_id===null?null:nodeMap.get(e.target_id);
 ck("edge source phase "+e.id,!!n&&n.phase===e.phase&&e.phase>=22&&e.phase<=26&&(e.eta===0||e.eta===1));
 ck("edge exact source contexts "+e.id,eq(e.source_contexts,n.contexts));
 ck("stored raw and destination relation "+e.id,eq(e.destination,e.phase===24?e.raw.slice(1):e.raw)&&e.raw.length===n.prefix.length);
 ck("stored physical evidence conjunction "+e.id,eq(Object.keys(e.partial_edge.checks),["phase_lt240","source_nonempty","source_bound","target_bound","inward_bound","high_exit_equal","moving_head","destination_equal"])&&e.partial_edge.value===Object.values(e.partial_edge.checks).every(Boolean));
 ck("stored physical exit comparison "+e.id,e.partial_edge.checks.high_exit_equal===(e.partial_edge.high_exit===e.partial_edge.required_high_exit));
 ck("stored guard fields relation "+e.id,eq(e.target_guard.base,e.destination.slice(0,-1))&&e.target_guard.head===e.target_guard.base[0]&&e.target_guard.value===(e.target_guard.head_ok&&e.target_guard.prefix27_ok));
 ck("stored source gate schedule "+e.id,e.source_gate.active===(e.phase<=24)&&e.source_gate.required_formula===(e.phase<=24?"floor(code/2^"+(e.phase-22)+")%2":"true"));
 const gateContexts=e.source_contexts.filter(c=>e.phase>24||e.source_gate.observed===Math.floor(c[1]/2**(e.phase-22))%2);
 ck("exact retained gate-context filter "+e.id,eq(e.gate_pass_contexts,gateContexts));
 const carried=e.partial_edge.value&&e.target_guard.value?e.gate_pass_contexts:[];
 ck("exact retained carried-context filter "+e.id,eq(e.carried_contexts,carried));
 ck("target iff carried context "+e.id,(e.target_id!==null)===(carried.length>0));
 if(target){
  ck("stored target row and phase "+e.id,target.phase===e.phase+1&&eq(target.prefix,e.destination));
  ck("all paired contexts retained at target "+e.id,carried.every(c=>target.contexts.some(t=>eq(t,c))));
 }
 branchChecks.push({edge:e.id,source:e.source_id,target:e.target_id,phase:e.phase,eta:e.eta,carried_contexts:e.carried_contexts});
}
for(const n of r.nodes.filter(n=>n.phase>22)){
 const incoming=r.edges.filter(e=>e.target_id===n.id).flatMap(e=>e.carried_contexts);
 ck("exact incoming context union "+n.id,eq(n.contexts,setPairs(incoming)));
}
function parseTree(text,label){
 let at=0,count=0;
 const ws=()=>{while(at<text.length&&/\s/.test(text[at]))at++;};
 const eat=s=>{ws();if(text.slice(at,at+s.length)!==s)throw new Error(label+" TOKEN "+s+" "+at);at+=s.length;};
 function go(depth){
  if(depth>16)throw new Error("TREE_DEPTH");
  ws();if(text[at]==="("){eat("(");const v=go(depth+1);eat(")");return v;}
  if(text.slice(at,at+6)===".empty"){eat(".empty");return [];}
  eat(".node");const left=go(depth+1);ws();const start=at;eat("[");
  while(at<text.length&&text[at]!=="]")at++;eat("]");
  const row=JSON.parse(text.slice(start,at));const right=go(depth+1);
  count++;if(count>20)throw new Error("TREE_LIMIT");
  return left.concat([row],right);
 }
 const rows=go(0);ws();ck("tree grammar "+label,at===text.length);
 ck("tree sorted physical literals "+label,rows.every((q,i)=>q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)&&(i===0||compareRow(rows[i-1],q)<0)));
 return rows;
}
const tables=[],tableMap=new Map();
for(let phase=22;phase<=27;phase++){
 for(let seed=0;seed<6;seed++){
  let codeSet=[0,1,2,3,4,5,6,7],rows=[seedRows[seed]];
  if(phase>22){
   const line=own("pTree"+phase).body.split("\n").find(l=>l.startsWith("  | "+seed+" => "));
   const m=/^  \| \d+ => if code\.val∈\((\[[0-9,]*\]) : List Nat\) then (.*) else \.empty$/.exec(line||"");
   ck("literal code-branch shape "+phase+"/"+seed,!!m);
   codeSet=JSON.parse(m[1]);rows=parseTree(m[2],phase+"/"+seed);
  }
  for(let code=0;code<8;code++){
   const actual=codeSet.includes(code)?rows:[];
   const expected=sortedRows(r.nodes.filter(n=>n.phase===phase&&n.contexts.some(c=>c[0]===seed&&c[1]===code)).map(n=>n.prefix));
   ck("complete table "+phase+"/"+seed+"/"+code,eq(actual,expected));
   tables.push({phase,seed,code,rows:actual});tableMap.set(phase+"/"+seed+"/"+code,actual);
  }
 }
}
for(let phase=22;phase<=27;phase++){
 ck("members accessor "+phase,own("pAt"+phase).body.trim()==="members (pTree"+phase+" i code)");
 ck("forest leaf accessor "+phase,own("pForest"+phase).body.trim()===".leaf (pTree"+phase+" i code)");
}
for(let seed=0;seed<6;seed++)for(let s=22;s<=26;s++){
 const d=own("step"+s+"_"+seed),fin="(⟨"+seed+", by decide⟩ : Fin 6)";
 const req=s===22?"code.val%2":s===23?"(code.val/2)%2":"(code.val/4)%2";
 const statement=s<=24?"forcedOneStepClaim "+s+" ("+req+") (pAt"+s+" "+fin+" code) (pForest"+(s+1)+" "+fin+" code)":
   "forestStepClaim "+s+" (pAt"+s+" "+fin+" code) (pForest"+(s+1)+" "+fin+" code) (oneGuard "+(s+1)+")";
 const type=("theorem step"+s+"_"+seed+" : ∀ code : Fin 8, "+statement).replace(/\s+/g," ").trim();
 ck("full finite type "+s+"/"+seed,d.type.replace(/\s+/g," ").trim()===type);
 ck("closed kernel body "+s+"/"+seed,d.body.trim()==="by\n  decide +kernel");
}
ck("both actual inlet bits forced claim",called("forcedOneStepClaim").full.includes("∀ eta : Fin 2")&&called("forcedOneStepClaim").full.includes("gateOne required q eta.val=true →")&&called("forcedOneStepClaim").full.includes("partialEdgeB s q")&&called("forcedOneStepClaim").full.includes("oneGuard (s+1)"));
ck("both actual inlet bits unforced claim",called("forestStepClaim").full.includes("∀ c : Fin 2")&&called("forestStepClaim").full.includes("partialEdgeB s q")&&called("forestStepClaim").full.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →"));
for(let s=22;s<=26;s++){
 const d=own("step"+s);
 ck("six complete dispatcher branches "+s,Array.from({length:6},(_,i)=>"exact step"+s+"_"+i+" code").every(x=>d.body.includes(x))&&!d.body.includes("decide +kernel"));
}
const terminalRows=[];
for(let i=0;i<6;i++){
 const line=own("terminalRows").body.split("\n").find(l=>l.startsWith("  | "+i+" => "));
 const literal=JSON.parse(line.slice(line.indexOf("=>")+2));
 const expected=tableMap.get("27/"+i+"/"+(i<2?4:5));
 ck("per-seed endpoint literal "+i,eq(literal,expected));
 terminalRows.push(literal);
 for(let code=0;code<8;code++)ck("wrong code has empty final table "+i+"/"+code,code===(i<2?4:5)||tableMap.get("27/"+i+"/"+code).length===0);
}
const allTerm=JSON.parse(own("allTerminalRows").body.trim());
ck("full six endpoint union",eq(allTerm,sortedRows(r.nodes.filter(n=>n.phase===27).map(n=>n.prefix))));
ck("exact phase27 take12 cover",allTerm.length===6&&allTerm.every(q=>q.length===12&&eq(q.slice(0,11),[14,13,6,4,6,5,2,8,13,9,9]))&&eq(allTerm.map(q=>q[11]),[6,11,12,13,14,15]));
const witnessPrefix=new Map();
for(const line of own("nodePrefix").body.split("\n")){
 const m=/^  \| (\d+) => (\[[0-9,]*\])$/.exec(line);
 if(m)witnessPrefix.set(Number(m[1]),JSON.parse(m[2]));
}
ck("all thirty witness node literals",witnessPrefix.size===30&&r.nodes.every(n=>eq(witnessPrefix.get(n.id),n.prefix)));
const traceTables=[];
for(let i=0;i<6;i++){
 const line=own("traceNodeIds").body.split("\n").find(l=>l.startsWith("  | "+i+" => "));
 const m=/^  \| \d+ => \((.*) : List \(List Nat\)\)\.getD pattern\.val \[\]$/.exec(line||"");
 ck("trace table grammar "+i,!!m);traceTables[i]=JSON.parse(m[1]);
 ck("thirtytwo fixed inlet words "+i,traceTables[i].length===32&&traceTables[i].every(q=>q.length===6));
}
const pathBindings=[],wordsBySeed=Array.from({length:6},()=>[]);
for(let k=0;k<r.paths.length;k++){
 const p=r.paths[k],es=p.edge_ids.map(id=>edgeMap.get(id));
 ck("five saved edges per local path "+k,es.length===5&&es.every(Boolean));
 const ids=[es[0].source_id,...es.map(e=>e.target_id)],word=es.reduce((v,e,j)=>v+e.eta*2**j,0);
 ck("same seed and packed code path "+k,p.code===(p.seed<2?4:5)&&es.every(e=>e.carried_contexts.some(c=>c[0]===p.seed&&c[1]===p.code)));
 ck("exact consecutive row identities "+k,es.every((e,j)=>e.phase===22+j&&e.source_id===ids[j]&&e.target_id===ids[j+1]));
 ck("exact saved initial and final row "+k,eq(nodeMap.get(ids[0]).prefix,seedRows[p.seed])&&p.terminal_id===ids[5]&&eq(nodeMap.get(ids[5]).prefix,p.terminal_prefix));
 ck("full source path literal "+k,eq(traceTables[p.seed][word],ids));
 wordsBySeed[p.seed].push(word);pathBindings.push({seed:p.seed,code:p.code,word,edge_ids:p.edge_ids,node_ids:ids});
}
for(let i=0;i<6;i++)ck("all and only32 inlet words "+i,eq(wordsBySeed[i].slice().sort((a,b)=>a-b),Array.from({length:32},(_,j)=>j)));
ck("trace inlet definition",own("traceInlets").body.trim()==="[pattern.val%2,(pattern.val/2)%2,(pattern.val/4)%2,(pattern.val/8)%2,(pattern.val/16)%2]");
const trace=own("traceCheck").body;
ck("trace full physical and target guard",trace.includes("partialEdgeB (22+j) q r c && oneGuard (23+j) r"));
ck("trace first three source gates",trace.includes("if j<3 then gateOne ((survivingCode i/2^j)%2) q c else true"));
ck("trace lengths seed and inlet bounds",trace.includes("qs.length=6")&&trace.includes("cs.length=5")&&trace.includes("qs.getD 0 []=seed i")&&trace.includes("cs.all (fun c => decide (c≤1))"));
for(let i=0;i<6;i++)ck("witness finite body "+i,own("traces_"+i).type.includes("∀ pattern : Fin 32")&&own("traces_"+i).body.trim()==="by\n  decide +kernel");
const actual=own("caps_seed_code_and_endpoint");
ck("same actual packed-code equation",actual.type.includes("highCarry (b+22) (rows.getD (b+22) []) 12+")&&actual.type.includes("2*highCarry (b+23) (rows.getD (b+23) []) 12+")&&actual.type.includes("4*highCarry (b+24) (rows.getD (b+24) []) 12"));
ck("actual premise scope",actual.type.includes("(hw15 : 15≤width)")&&actual.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&actual.type.includes("(h27 :")&&actual.type.includes("(h36 :")&&actual.type.includes("(hseed : (rows.getD (b+22) []).take 13=seed i)"));
ck("actual source and result depths",actual.type.includes("code.val=survivingCode i ∧")&&actual.type.includes("(rows.getD (b+27) []).take 12∈terminalRows i"));
for(const [s,k,g] of [[22,13,"gates.1.1"],[23,13,"gates.2.1.1"],[24,13,"gates.2.2.1"]]){
 ck("actual forced stage "+s,actual.body.includes(s+" (by decide) "+k+" (by decide)")&&actual.body.includes(g+" hg"+(s+1)+" (step"+s+" i code)"));
}
for(const s of [25,26])ck("actual unforced stage "+s,actual.body.includes(s+" (by decide) 12 (by decide)")&&actual.body.includes("(oneGuard "+(s+1)+") at"+s+" hg"+(s+1)+" (step"+s+" i code)"));
ck("no saved witness in actual type",!actual.type.includes("trace")&&!actual.type.includes("saved")&&!actual.type.includes("ProviderCertificate"));
const survivorCount=r.seed_context_summaries.reduce((n,x)=>n+x.codes.filter(c=>c.status==="SURVIVES_THROUGH27").length,0);
ck("complete original counts",r.status==="COMPLETE"&&r.counts.physical_nodes===30&&r.counts.bit_obligations===48&&r.counts.carried_edges===48&&r.counts.terminal_nodes===6&&r.counts.complete_paths===192&&r.counts.surviving_contexts===6&&r.paths.length===192&&survivorCount===6);
ck("no extrapolated original scope",r.qualification.native==="NOT_INVOKED"&&r.qualification.old_shorter4238==="CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED");
return {schema:"p196-six-head22-27-independent-full-comparison-v1",status:"STATIC_SOURCE_API_AND_SAVED_LITERAL_CHECKS_PASS",checks,counts:{checks:checks.length,files:47,new_sources:11,own:81,called:34,prints:53,closed_steps:30,tables:tables.length,nodes:30,stored_edges:48,saved_paths:pathBindings.length},complete_declarations:apiChecks,table_comparison:tables,paired_branch_bindings:branchChecks,path_bindings:pathBindings,method:"Full source/API bytes and static retained literal/context/edge/path comparisons. No physical recurrence, gate quotient from a prefix, target guard, classifier, evaluator, generator, old proof or native tool was invoked."};
}