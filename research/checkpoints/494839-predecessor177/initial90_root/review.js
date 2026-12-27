function review(input, hashUtf8, byteLength) {
const checks=[],issues=[];function ck(n,v){checks.push({name:n,pass:!!v});if(!v)throw Error(n);}
function norm(s){return s.replace(/\s+/g,"");}
function body(h){if(typeof input.texts[h]!=="string")throw Error("missing "+h);return input.texts[h];}
function pin(n,s,p){ck(n+" bytes",byteLength(s)===p.bytes);ck(n+" sha256",hashUtf8(s)===p.sha256);}
const ix=input.index,rs=ix.records,byName=new Map();let prints=0,decls=0,finite=0;
ck("90 source records",rs.length===90);
for(const r of rs){const s=body(r.pin.git_blob);pin(r.module,s,r.pin);byName.set(r.module.split(".").pop(),s);
ck(r.module+" namespace",s.includes("namespace W20ScalarT240.Terminal22Selected16InitialCoverage"));
ck(r.module+" no unchecked proof constructs",!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b|^\s*axiom\s/m.test(s));
const ps=[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>ix.namespace+"."+m[1]);
ck(r.module+" full print list",JSON.stringify(ps)===JSON.stringify(r.printed_declarations));prints+=ps.length;
decls+=[...s.matchAll(/^(?:def|theorem|lemma|structure|inductive)\s+\w+/gm)].length;
ck(r.module+" imports",JSON.stringify([...s.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(r.imports));}
ck("1541 printed endpoints",prints===1541);ck("1570 own declarations",decls===1570);
for(const r of input.api.sources)pin("called "+r.module,body(r.pin.git_blob),r.pin);
for(const r of input.api.records){ck("complete API "+r.qualified_name,body(r.source.git_blob).includes(r.full));
ck("API span length "+r.qualified_name,byteLength(r.full)===r.end_byte-r.start_byte);}
ck("13 called APIs",input.api.records.length===13);
const prefix="Terminal22Selected16InitialCoverage";
function text(s){const t=byName.get(prefix+s);if(!t)throw Error("missing "+s);return t;}
function raw(i,u,v){return "(partialRaw 21 (sourcePrefix ("+i+":Fin 4)++["+u+","+v+",w.val]) eta.val)";}
function linked(i,u,v){return "("+u+"+("+v+"+(w.val+eta.val)/10)/10)/10=caseCarry ("+i+":Fin 4)";}
function cov(i,q){return "(forestContains ("+q+".take 13) Terminal22Preimage171Earlier.oneTree22 || (forestContains ("+q+".take 14) Terminal22Preimage171Earlier.twoTree22 || forestContains "+q+" incomingForest"+i+"))=true";}
function d(s,n){const m=new RegExp("^theorem "+n+"(?=[\\s(:])","m").exec(s);if(!m)throw Error("missing "+n);const e=s.indexOf("#print axioms "+n,m.index);if(e<0)throw Error("print "+n);return s.slice(m.index,e).trim();}
for(let i=0;i<4;i++){
 for(let u=0;u<19;u++){const s=text("Case"+i+"Source"+String(u).padStart(2,"0"));
  for(let v=0;v<19;v++){const n="cover_"+i+"_"+String(u).padStart(2,"0")+"_"+String(v).padStart(2,"0");
   const e="theorem "+n+" : ∀ w : Fin 19, ∀ eta : Fin 2, "+linked(i,u,v)+" → "+cov(i,raw(i,u,v))+" := by decide +kernel";
   ck("universal fixed pair "+n,norm(d(s,n))===norm(e));finite++;}
  const n="cover_"+i+"_"+String(u).padStart(2,"0"),t=d(s,n);
  const e="theorem "+n+" : ∀ v w : Fin 19, ∀ eta : Fin 2, "+linked(i,u,"v.val")+" → "+cov(i,raw(i,u,"v.val"))+" := by";
  ck("union type "+n,norm(t).startsWith(norm(e)));
  const a=[...t.matchAll(/· simpa only \[h(\d+)\] using \(cover_(\d+)_(\d+)_(\d+) w eta\)/g)];
  ck("union19 branches "+n,a.length===19&&a.every((m,j)=>+m[1]===j&&+m[2]===i&&+m[3]===u&&+m[4]===j));
  ck("union finite range "+n,t.includes("have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt")&&t.includes(":= by omega"));
 }
 const s=text("Case"+i),n="incoming_cover_"+i,t=d(s,n);
 const e="theorem "+n+" : ∀ u v w : Fin 19, ∀ eta : Fin 2, "+linked(i,"u.val","v.val")+" → "+cov(i,raw(i,"u.val","v.val"))+" := by";
 ck("case universal type "+i,norm(t).startsWith(norm(e)));
 const a=[...t.matchAll(/· simpa only \[h(\d+)\] using \(cover_(\d+)_(\d+) v w eta\)/g)];
 ck("case19 branches "+i,a.length===19&&a.every((m,j)=>+m[1]===j&&+m[2]===i&&+m[3]===j));
 const m=d(s,"incoming_membership_"+i);
 ck("same witness membership "+i,m.includes("incoming_cover_"+i+" u v w eta hlinked")&&["hOne","hTwo","hThree"].every(h=>m.includes("forest_contains_mem _ _ "+h)));
 ck("no chosen witness "+i,!/\b(?:Classical|choose|exists|obtain)\b/.test(m));
 const c=d(s,"caps_initial_cover_"+i);
 ck("same actual supplier "+i,c.includes("Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15")&&c.includes("("+i+":Fin 4) hcase")&&c.includes("incoming_membership_"+i));
 ck("actual13/14/15 "+i,[13,14,15].every(k=>c.includes("(rows.getD (b+22) []).take "+k)));
 ck("residual retained "+i,c.includes("forestMembers incomingForest"+i));
}
ck("1444 finite pairs",finite===1444);
function tree(expr){const tok=expr.match(/\.empty|\.node|\(|\)|\[[0-9,]*\]/g)||[];let p=0,rows=[],depth=0;
 function go(d){depth=Math.max(depth,d);if(tok[p]===".empty"){p++;return;}if(tok[p++]!=="("||tok[p++]!==".node")throw Error("tree opening");go(d+1);const q=tok[p++];if(!q||!q.startsWith("["))throw Error("tree row");rows.push(JSON.parse(q));go(d+1);if(tok[p++]!==")")throw Error("tree closing");}
 go(0);if(p!==tok.length)throw Error("tree remainder");return{rows,depth};}
let candidates=0,residuals=0;
for(const c of input.literals.cases){const i=c.case,s=text("Trees"+i);
 for(const kind of ["candidate","residual"]){const m=new RegExp("def "+kind+"Tree"+i+" : PrefixTree :=\\n([\\s\\S]*?)\\n\\ndef ").exec(s);if(!m)throw Error("tree "+i+kind);
 const q=tree(m[1]);ck(kind+" literal hash "+i,hashUtf8(JSON.stringify(q.rows))===c[kind+"_rows_sha256"]);
 ck(kind+" count "+i,q.rows.length===c[kind+"_count"]);ck(kind+" width/range "+i,q.rows.every(r=>r.length===15&&r.every(n=>Number.isInteger(n)&&n>=0&&n<=18)));
 ck(kind+" unique "+i,new Set(q.rows.map(r=>JSON.stringify(r))).size===q.rows.length);ck(kind+" balanced structure "+i,q.depth<=15);
 if(kind==="candidate")candidates+=q.rows.length;else residuals+=q.rows.length;}
 ck("candidate/residual join "+i,norm(s).includes(norm("def incomingForest"+i+" : Forest := .join (.leaf candidateTree"+i+") (.leaf residualTree"+i+")")));}
ck("19550 candidates",candidates===19550);ck("2740 residuals",residuals===2740);
const graph=new Map(input.imports.records.map(r=>[r.module,r.imports]));let bound=0;
for(const [phase,rows]of Object.entries(input.literals.bound_shorter_rows)){const s=text("Bound"+phase);
const m=new RegExp("def coveredRows"+phase+" : List \\(List Nat\\) :=\\n\\s*(\\[.*\\])").exec(s);
ck("bound literals "+phase,!!m&&JSON.stringify(JSON.parse(m[1]))===JSON.stringify(rows));bound+=rows.length;
ck("bound all rows "+phase,norm(s).includes(norm("(coveredRows"+phase+".all (fun q => forestContains q Terminal22Preimage171Earlier.oneTree"+phase+"))=true := by decide +kernel")));
ck("bound membership "+phase,s.includes("List.all_eq_true.mp covered_rows_"+phase+" q hq"));
const start="P196.W20ScalarT240."+prefix+"Bound"+phase,todo=[start],seen=new Set();while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);for(const z of graph.get(n)||[])todo.push(z);}
if(s.includes("open Terminal22Selected220IncomingCover")&&!seen.has("P196.W20ScalarT240.Terminal22Selected220IncomingCover"))issues.push({kind:"UNUSED_OPEN_NAMESPACE_NOT_IN_IMPORT_CLOSURE",module:start,reachable:seen.size,repair:"Remove unused open only; preserve mathematical declarations."});}
ck("seven bound prefixes",bound===7);ck("residual final endpoint",text("Finite").includes("residualRows1++residualRows2++residualRows3"));
return{schema:"p196-root-initial90-source-semantic-review-v1",status:issues.length?"SOURCE_REPAIR_REQUIRED":"SOURCE_MATH_API_REVIEW_CLOSED_NOT_INVOKED",checks,issues,counts:{source_files:90,own_declarations:decls,printed_endpoints:prints,fixed_pairs:finite,candidate_rows:candidates,residual_rows:residuals,bound_shorter_prefixes:bound,called_APIs:13},actions:{recurrence_evaluations:0,feasibility_queries:0,Lean_invocations:0},qualification:"Only source/API/literal identities and universal actual-row bindings were checked; no finite certificate was evaluated."};
}