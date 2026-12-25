// Source-only generator for the one-hop Lean proof DAG.
// It never evaluates the complete candidate and never invokes Lean or a checker.
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { resolve, join } from "node:path";
import { fileURLToPath } from "node:url";

function buildStepDAG(){
 const prefixes=[[7,4,9],[14,8,18],[5,13,17],[11,7,16],[2,9,14],[5,9,9],[11,9,9]],clock=[0,1,0,1,0,0,1,0,0];
 function literalStep(q,g,b){
  const [a,bb,c,d]=q.map(BigInt),B=BigInt(b),G=BigInt(g);
  const h3=(d+B)/10n,h2=(c+h3)/10n,h1=(bb+h2)/10n,h0=(a+h1)/10n;
  const l1=a/10n,l2=(bb+l1)/10n,l3=(c+l2)/10n;if(h0!==G)return null;
  const out=G===0n?[a%10n+(a+h1)%10n,(bb+l1)%10n+(bb+h2)%10n,(c+l2)%10n+(c+h3)%10n,(d+l3)%10n+(d+B)%10n]:
   [1n+a%10n,(bb+l1)%10n+(a+h1)%10n,(c+l2)%10n+(bb+h2)%10n,(d+l3)%10n+(c+h3)%10n];
  if(out.some(x=>x<0n||x>18n))throw Error("quad bound");return out.map(Number);
 }
 function literalHop(k,q,b){const r=literalStep(q,clock[k],b);if(!r)return null;if(k<6&&r.slice(0,3).some((x,i)=>x!==prefixes[k+1][i]))return null;return r;}
 const headRows=[Array.from({length:19},(_,x)=>({x,q:[7,4,9,x]}))],headEdges=[],certificates=[],tailRows=[],tailEdges=[];
 for(let k=0;k<6;k++){
  const next=[],edges=[],certs=[],cm=new Map(),nm=new Map();
  for(let i=0;i<headRows[k].length;i++)for(const bit of[0,1]){
   const n=headRows[k][i],key=JSON.stringify([n.q,bit]);let ci=cm.get(key);
   if(ci===undefined){ci=certs.length;cm.set(key,ci);certs.push({q:n.q,b:bit,out:literalHop(k,n.q,bit)});}
   const out=certs[ci].out;let to=null;if(out!==null){const n2={x:n.x,q:out},nk=JSON.stringify(n2);to=nm.get(nk);if(to===undefined){to=next.length;nm.set(nk,to);next.push(n2);}}
   edges.push({node:i,bit,certificate:ci,to});
  }
  headRows.push(next);headEdges.push(edges);certificates.push(certs);
 }
 const t0=[],tm=new Map();for(const n of headRows[6]){const t={u:n.q[3],q:n.q},key=JSON.stringify(t);if(!tm.has(key)){tm.set(key,t0.length);t0.push(t);}}tailRows.push(t0);
 for(let k=6;k<9;k++){
  const next=[],edges=[],certs=[],cm=new Map(),nm=new Map();
  for(let i=0;i<tailRows[k-6].length;i++)for(const bit of[0,1]){
   const n=tailRows[k-6][i],key=JSON.stringify([n.q,bit]);let ci=cm.get(key);
   if(ci===undefined){ci=certs.length;cm.set(key,ci);certs.push({q:n.q,b:bit,out:literalHop(k,n.q,bit)});}
   const out=certs[ci].out;let to=null;if(out!==null){const n2={u:n.u,q:out},nk=JSON.stringify(n2);to=nm.get(nk);if(to===undefined){to=next.length;nm.set(nk,to);next.push(n2);}}
   edges.push({node:i,bit,certificate:ci,to});
  }
  tailRows.push(next);tailEdges.push(edges);certificates.push(certs);
 }
 return {schema:"p196-r95-one-hop-classifier-dag-v1",status:"UNVERIFIED_LEAN_CERTIFICATE_GENERATOR_DATA",clock,prefixes,certificates,scope:"Each generated certificate evaluates one literal hop only. No call to the nine-step candidate, no enumeration of code:Fin512, and no accepted-input lookup assumption.",original_candidate_calls:0,representation:"Head rows retain initial x; tail rows retain row-six result u and discard x after its support is proved.",headRows,headEdges,tailRows,tailEdges,tailTerminal:tailRows[3].map((n,node)=>({node,low:n.q.every(x=>x<=9),supported:[4,5,6,7,9].includes(n.u)}))};
}

function renderClassifier(original,g){
 const Q=q=>"⟨"+q.join(", ")+"⟩",N=i=>"n"+String(i).padStart(3,"0"),E=(k,i)=>"edge"+k+"_"+String(i).padStart(3,"0");
 const orProof=(vals,v)=>{const i=vals.indexOf(v);if(i<0)throw Error("unsupported");let s=i===vals.length-1?"rfl":"Or.inl rfl";for(let j=0;j<i;j++)s="Or.inr ("+s+")";return s;};
 const out=[];
 out.push(`/-!
Private one-hop certificate DAG.
Each edge theorem reduces one literal step (and at most one prefix guard).
The continuation lemmas expose one Option.bind at a time; no closed theorem
reduces the complete nine-step candidate. The generator's finite graph is
not an assumption: its initial coverage, every edge, and terminal support
are all proved below.
-/\n`);
 out.push("private def StartSupported (x : Nat) : Prop :=\n  x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9\n");
 out.push("private def EndSupported (u : Nat) : Prop :=\n  u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9\n");
 for(let k=0;k<9;k++)out.push(`private def hop${k} (q : Quad) (b : Nat) : Option Quad :=\n  `+(k<6?`(step q ${g.clock[k]} b).bind (fun r => withPrefix r ${g.prefixes[k+1].join(" ")})`:`step q ${g.clock[k]} b`)+"\n");
 out.push("private def run9 (v : Nat) (q : Quad) : Option Nat :=\n  if q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9 then some v else none\n");
 for(let k=8;k>=0;k--){
  const args=k>=6?"(v : Nat) (q : Quad) (code : Nat)":"(q : Quad) (code : Nat)";
  const next=k===8?"run9 v r":k>=6?`run${k+1} v r code`:k===5?"run6 r.d r code":`run${k+1} r code`;
  out.push(`private def run${k} ${args} : Option Nat :=\n  (hop${k} q (cut code ${k})).bind (fun r => ${next})\n`);
 }
 out.push(`private theorem candidate_runs (x code : Nat) :\n    candidate x code = run0 ⟨7, 4, 9, x⟩ code := by\n  simp only [candidate, ${Array.from({length:10},(_,i)=>"run"+i).join(", ")},\n    ${Array.from({length:9},(_,i)=>"hop"+i).join(", ")}, Option.bind_assoc]\n`);
 out.push("private theorem cut_binary (code i : Nat) :\n    cut code i = 0 ∨ cut code i = 1 := by\n  have hlt : cut code i < 2 := Nat.mod_lt _ (by decide)\n  omega\n");
 for(let k=0;k<7;k++){
  out.push(`private inductive Head${k} : Nat → Quad → Prop where\n`+g.headRows[k].map((n,i)=>`  | ${N(i)} : Head${k} ${n.x} ${Q(n.q)}`).join("\n")+"\n");
 }
 for(let j=0;j<4;j++){
  const k=j+6;out.push(`private inductive Tail${k} : Nat → Quad → Prop where\n`+g.tailRows[j].map((n,i)=>`  | ${N(i)} : Tail${k} ${n.u} ${Q(n.q)}`).join("\n")+"\n");
 }
 for(let k=0;k<9;k++)for(let i=0;i<g.certificates[k].length;i++){
  const c=g.certificates[k][i];out.push(`private theorem ${E(k,i)} :\n    hop${k} ${Q(c.q)} ${c.b} = ${c.out?"some "+Q(c.out):"none"} := by\n  rfl\n`);
 }
 for(let k=0;k<9;k++){
  const head=k<6,rows=head?g.headRows[k]:g.tailRows[k-6],edges=head?g.headEdges[k]:g.tailEdges[k-6],family=head?"Head":"Tail",origin=head?"x":"v";
  out.push(`private theorem ${head?"head":"tail"}_step${k}\n    (${origin} : Nat) (q r : Quad) (b : Nat)\n    (hrow : ${family}${k} ${origin} q) (hb : b = 0 ∨ b = 1)\n    (he : hop${k} q b = some r) : ${family}${k+1} ${origin} r := by\n  cases hrow with\n`+
   rows.map((n,i)=>{
    const branches=[0,1].map(b=>{const ed=edges.find(e=>e.node===i&&e.bit===b),cert=g.certificates[k][ed.certificate];
     let s=`    · rw [${E(k,ed.certificate)}] at he\n`;
     if(ed.to===null)s+="      cases he";
     else s+=`      have hr : ${Q(cert.out)} = r := Option.some.inj he\n      subst r\n      exact ${family}${k+1}.${N(ed.to)}`;
     return s;
    });return `  | ${N(i)} =>\n    rcases hb with rfl | rfl\n`+branches.join("\n");
   }).join("\n")+"\n");
 }
 out.push(`private theorem initial_state :\n    ∀ x : Fin 19, Head0 x.val ⟨7, 4, 9, x.val⟩ :=\n  `+
  g.headRows[0].map((_,i)=>(i===0?"Fin.cases ":"(Fin.cases ")+"Head0."+N(i)+"\n    ").join("")+
  "((fun z : Fin 0 => Fin.elim0 z))"+")".repeat(18)+"\n");
 out.push(`private theorem head_finish (x : Nat) (q : Quad) (hrow : Head6 x q) :\n    StartSupported x ∧ Tail6 q.d q := by\n  cases hrow with\n`+
  g.headRows[6].map((n,i)=>{const j=g.tailRows[0].findIndex(t=>t.u===n.q[3]&&JSON.stringify(t.q)===JSON.stringify(n.q));if(j<0)throw Error("tail match");return `  | ${N(i)} => exact ⟨${orProof([2,4,6,8,9],n.x)}, Tail6.${N(j)}⟩`;}).join("\n")+"\n");
 out.push(`private theorem terminal_supported (v : Nat) (q : Quad)\n    (hrow : Tail9 v q)\n    (hlow : q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9) :\n    EndSupported v := by\n  cases hrow with\n`+
  g.tailRows[3].map((n,i)=>{
   if(n.q.every(x=>x<=9))return`  | ${N(i)} => exact ${orProof([4,5,6,7,9],n.u)}`;
   const j=n.q.findIndex(x=>x>9),p=["hlow.1","hlow.2.1","hlow.2.2.1","hlow.2.2.2"][j];
   return`  | ${N(i)} =>\n    have hn : ¬ (${n.q[j]} ≤ 9) := by decide\n    exact False.elim (hn ${p})`;
  }).join("\n")+"\n");
 out.push(`private theorem run9_sound (v : Nat) (q : Quad) (u : Nat)\n    (hrow : Tail9 v q) (h : run9 v q = some u) : EndSupported u := by\n  by_cases ht : q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9\n  · rw [run9, if_pos ht] at h\n    have hu : v = u := Option.some.inj h\n    subst u\n    exact terminal_supported v q hrow ht\n  · rw [run9, if_neg ht] at h\n    cases h\n`);
 for(let k=8;k>=6;k--){
  const next=k===8?"run9 v r":`run${k+1} v r code`,call=k===8?"run9_sound v r u":`run${k+1}_sound v r code u`;
  out.push(`private theorem run${k}_sound (v : Nat) (q : Quad) (code u : Nat)\n    (hrow : Tail${k} v q) (h : run${k} v q code = some u) : EndSupported u := by\n  change (hop${k} q (cut code ${k})).bind (fun r => ${next}) = some u at h\n  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h\n  exact ${call}\n    (tail_step${k} v q r (cut code ${k}) hrow (cut_binary code ${k}) he) htail\n`);
 }
 out.push(`private theorem run5_sound (x : Nat) (q : Quad) (code u : Nat)\n    (hrow : Head5 x q) (h : run5 q code = some u) :\n    StartSupported x ∧ EndSupported u := by\n  change (hop5 q (cut code 5)).bind (fun r => run6 r.d r code) = some u at h\n  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h\n  have hnext := head_step5 x q r (cut code 5) hrow (cut_binary code 5) he\n  have hf := head_finish x r hnext\n  exact ⟨hf.1, run6_sound r.d r code u hf.2 htail⟩\n`);
 for(let k=4;k>=0;k--)out.push(`private theorem run${k}_sound (x : Nat) (q : Quad) (code u : Nat)\n    (hrow : Head${k} x q) (h : run${k} q code = some u) :\n    StartSupported x ∧ EndSupported u := by\n  change (hop${k} q (cut code ${k})).bind (fun r => run${k+1} r code) = some u at h\n  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h\n  exact run${k+1}_sound x r code u\n    (head_step${k} x q r (cut code ${k}) hrow (cut_binary code ${k}) he) htail\n`);
 const start=original.indexOf("/-!\nThe original finite domain"),stop=original.indexOf("/-- Necessary support for every accepted direct scalar candidate.");
 if(start<0||stop<0)throw Error("original markers");
 const headerStart=original.indexOf("theorem candidate_support",stop),bodyStart=original.indexOf(" := by",headerStart)+6,bodyEnd=original.indexOf("\n#print axioms candidate_support",bodyStart);
 const privateText=out.join("\n")+"\n";
 const newBody="\n  rw [candidate_runs] at h\n  exact run0_sound x.val ⟨7, 4, 9, x.val⟩ code.val u (initial_state x) h\n";
 const source=original.slice(0,start)+privateText+original.slice(stop,bodyStart)+newBody+original.slice(bodyEnd);
 return{source,privateText,newBody,patches:[{start,stop,before:original.slice(start,stop),after:privateText},{start:bodyStart,stop:bodyEnd,before:original.slice(bodyStart,bodyEnd),after:newBody}],publicType:original.slice(headerStart,bodyStart-6),originalPrefix:original.slice(0,start),originalSuffix:original.slice(bodyEnd)};
}

function validateStepDAG(original,source,audit,g,patches){
 const checks=[],check=(name,ok,detail={})=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),Q=q=>"⟨"+q.join(", ")+"⟩",N=i=>"n"+String(i).padStart(3,"0"),E=(k,i)=>"edge"+k+"_"+String(i).padStart(3,"0");
 let pos=0,fwd="",shift=0,rev=source,updated=[];
 for(const p of patches){check("original-span-"+p.start,original.slice(p.start,p.stop)===p.before);fwd+=original.slice(pos,p.start)+p.after;pos=p.stop;updated.push({...p,ns:p.start+shift,ne:p.start+shift+p.after.length});shift+=p.after.length-p.before.length;}fwd+=original.slice(pos);
 check("whole-forward",fwd===source);for(const p of updated.reverse()){check("new-span-"+p.start,rev.slice(p.ns,p.ne)===p.after);rev=rev.slice(0,p.ns)+p.before+rev.slice(p.ne);}check("whole-inverse",rev===original);
 const type=s=>s.slice(s.indexOf("theorem candidate_support"),s.indexOf(" := by",s.indexOf("theorem candidate_support"))),typebody=s=>type(s).slice("theorem candidate_support".length).trim(),atype=audit.slice(audit.indexOf("example")+7,audit.indexOf(" :=",audit.indexOf("example"))).trim();
 check("all-public-definitions-and-prefix",source.slice(0,patches[0].start)===original.slice(0,patches[0].start));check("complete-public-header",type(source)===type(original));check("expanded-audit-type",typebody(source)===atype);
 check("suffix-query-namespace",source.slice(source.indexOf("\n#print axioms candidate_support"))===original.slice(original.indexOf("\n#print axioms candidate_support")));
 check("only-public-endpoint",[...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]).join(",")==="candidate_support");
 check("no-proof-bypass",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
 check("no-closed-candidate-computation",!/\bcandidate\s+\d/.test(source));check("old-block-chain-removed",!/\b(checkBlock|Classified|classified_all|block_\d|case_\d)\b/.test(source));
 check("single-binary-bound-omega",(source.match(/\bomega\b/g)||[]).length===1&&source.includes("have hlt : cut code i < 2 := Nat.mod_lt _ (by decide)\n  omega"));
 check("clock-prefix-values",eq(g.clock,[0,1,0,1,0,0,1,0,0])&&eq(g.prefixes,[[7,4,9],[14,8,18],[5,13,17],[11,7,16],[2,9,14],[5,9,9],[11,9,9]]));
 check("initial19-exact",g.headRows[0].length===19&&g.headRows[0].every((r,i)=>r.x===i&&eq(r.q,[7,4,9,i])));
 for(let k=0;k<7;k++){const rows=g.headRows[k];check("head-uniqueness-"+k,new Set(rows.map(x=>JSON.stringify(x))).size===rows.length);check("head-prefix-"+k,rows.every(n=>eq(n.q.slice(0,3),g.prefixes[k])));check("head-constructors-"+k,source.includes(`private inductive Head${k} : Nat → Quad → Prop where\n`+rows.map((n,i)=>`  | ${N(i)} : Head${k} ${n.x} ${Q(n.q)}`).join("\n")+"\n"),{states:rows.length});}
 for(let j=0;j<4;j++){const k=j+6,rows=g.tailRows[j];check("tail-uniqueness-"+k,new Set(rows.map(x=>JSON.stringify(x))).size===rows.length);check("tail-constructors-"+k,source.includes(`private inductive Tail${k} : Nat → Quad → Prop where\n`+rows.map((n,i)=>`  | ${N(i)} : Tail${k} ${n.u} ${Q(n.q)}`).join("\n")+"\n"),{states:rows.length});}
 let totalCerts=0,totalEdges=0,good=0,bad=0;
 for(let k=0;k<9;k++){
  const head=k<6,rows=head?g.headRows[k]:g.tailRows[k-6],next=head?g.headRows[k+1]:g.tailRows[k-5],edges=head?g.headEdges[k]:g.tailEdges[k-6],certs=g.certificates[k],family=head?"Head":"Tail",start=source.indexOf(`private theorem ${head?"head":"tail"}_step${k}`),stop=source.indexOf("\nprivate ",start+1),body=source.slice(start,stop),used=new Set();
  check("certificate-uniqueness-"+k,new Set(certs.map(c=>JSON.stringify([c.q,c.b]))).size===certs.length);
  check("all-one-hop-rfl-statements-"+k,certs.every((c,i)=>source.includes(`private theorem ${E(k,i)} :\n    hop${k} ${Q(c.q)} ${c.b} = ${c.out?"some "+Q(c.out):"none"} := by\n  rfl\n`)),{certificates:certs.length});totalCerts+=certs.length;
  check("two-edges-per-state-"+k,edges.length===2*rows.length&&new Set(edges.map(e=>e.node+":"+e.bit)).size===edges.length&&rows.every((_,i)=>[0,1].every(b=>edges.some(e=>e.node===i&&e.bit===b))),{states:rows.length,cases:edges.length});
  check("all-closure-cases-"+k,[...body.matchAll(/^  \| (n\d+) =>/gm)].map(m=>m[1]).join(",")===rows.map((_,i)=>N(i)).join(","));
  check("every-edge-source-and-correlated-target-"+k,edges.every(e=>{
   const c=certs[e.certificate],from=rows[e.node];if(!c||!eq(c.q,from.q)||c.b!==e.bit)return false;used.add(e.certificate);totalEdges++;
   const cs=body.indexOf("  | "+N(e.node)+" =>"),ce=body.indexOf("\n  | ",cs+1),cb=body.slice(cs,ce<0?undefined:ce),marker=`    · rw [${E(k,e.certificate)}] at he\n`;
   if(e.to===null){bad++;return c.out===null&&cb.includes(marker+"      cases he");}
   const t=next[e.to];good++;return !!t&&c.out!==null&&eq(t.q,c.out)&&(head?t.x===from.x:t.u===from.u)&&cb.includes(marker+`      have hr : ${Q(c.out)} = r := Option.some.inj he\n      subst r\n      exact ${family}${k+1}.${N(e.to)}`);
  }));
  check("every-certificate-used-"+k,used.size===certs.length);
 }
 check("totals",totalCerts===272&&totalEdges===454,{totalCerts,totalEdges,good,bad});
 const initial=source.slice(source.indexOf("private theorem initial_state"),source.indexOf("private theorem head_finish"));check("19-Fin-cases",initial.match(/\bFin\.cases\b/g).length===19&&initial.includes("fun z : Fin 0 => Fin.elim0 z"));
 const finish=source.slice(source.indexOf("private theorem head_finish"),source.indexOf("private theorem terminal_supported"));check("head-finish-coverage",g.headRows[6].every(n=>[2,4,6,8,9].includes(n.x)&&g.tailRows[0].some(t=>t.u===n.q[3]&&eq(t.q,n.q)))&&finish.match(/^  \| n\d+ =>/gm).length===g.headRows[6].length);
 const terminal=source.slice(source.indexOf("private theorem terminal_supported"),source.indexOf("private theorem run9_sound"));check("terminal-all44-cases",terminal.match(/^  \| n\d+ =>/gm).length===g.tailRows[3].length);let lows=0;
 check("terminal-support-or-contradiction",g.tailRows[3].every((n,i)=>{const s=terminal.indexOf("  | "+N(i)+" =>"),e=terminal.indexOf("\n  | ",s+1),body=terminal.slice(s,e<0?undefined:e);if(n.q.every(x=>x<=9)){lows++;return[4,5,6,7,9].includes(n.u)&&body.includes("exact Or.");}const j=n.q.findIndex(x=>x>9),p=["hlow.1","hlow.2.1","hlow.2.2.1","hlow.2.2.2"][j];return body.includes(`have hn : ¬ (${n.q[j]} ≤ 9) := by decide`)&&body.includes("hn "+p);}));
 check("terminal16low",lows===16);
 for(let k=0;k<9;k++){const s=source.indexOf(`private theorem run${k}_sound`),e=source.indexOf("\nprivate ",s+1),b=source.slice(s,e<0?source.indexOf("/-- Necessary support",s):e);check("one-bind-continuation-"+k,(b.match(/Option\.bind_eq_some\.mp/g)||[]).length===1&&b.includes(`cut code ${k}`)&&b.includes(`cut_binary code ${k}`)&&b.includes(k<6?`head_step${k}`:`tail_step${k}`)&&b.includes(`run${k+1}_sound`)&&!b.includes("simp ")&&!b.includes("candidate"));}
 check("return-is-same-row6-fourth",source.includes("fun r => run6 r.d r code")&&source.includes("exact ⟨hf.1, run6_sound r.d r code u hf.2 htail⟩"));
 check("new-public-body",source.includes("  rw [candidate_runs] at h\n  exact run0_sound x.val ⟨7, 4, 9, x.val⟩ code.val u (initial_state x) h"));
 check("options-unchanged",eq(source.match(/^set_option.*$/gm),original.match(/^set_option.*$/gm)));
 return {schema:"p196-source-mechanical-validation-v1",status:"STATIC_PASS_NATIVE_UNATTEMPTED",checks_passed:checks.length,checks_failed:0,checks,counts:{unique_one_hop_certificates:totalCerts,binary_transition_cases:totalEdges,valid_local_edges:good,invalid_local_edges:bad,head_states:g.headRows.map(x=>x.length),tail_states:g.tailRows.map(x=>x.length),terminal_low_states:lows},native_calls:0,full_candidate_evaluations:0};
}

export { buildStepDAG, renderClassifier, validateStepDAG };

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 5) throw new Error("usage: node generate_step_dag.mjs ORIGINAL_SOURCE ORIGINAL_AUDIT OUTPUT_DIRECTORY");
  const original = readFileSync(process.argv[2], "utf8");
  const audit = readFileSync(process.argv[3], "utf8");
  const directory = process.argv[4];
  const graph = buildStepDAG();
  const rendered = renderClassifier(original, graph);
  const validation = validateStepDAG(original, rendered.source, audit, graph, rendered.patches);
  mkdirSync(directory, { recursive: true });
  writeFileSync(join(directory, "OuterElevenNineFourthColumnClassifier.lean.txt"), rendered.source);
  writeFileSync(join(directory, "ImportedAudit.lean.txt"), audit);
  writeFileSync(join(directory, "STEP_DAG.json"), JSON.stringify(graph, null, 2) + "\n");
  writeFileSync(join(directory, "GENERATOR_VALIDATION.json"), JSON.stringify(validation, null, 2) + "\n");
  writeFileSync(join(directory, "REVERSIBLE_PATCHES.json"), JSON.stringify(rendered.patches, null, 2) + "\n");
  process.stdout.write(JSON.stringify({status: validation.status, checks_passed: validation.checks_passed, counts: validation.counts, native_calls: 0, full_candidate_evaluations: 0}) + "\n");
}
