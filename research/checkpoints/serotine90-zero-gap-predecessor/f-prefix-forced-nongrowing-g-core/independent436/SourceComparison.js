"use strict";
function observeFToGPeer436(input,U){
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r)),s=body("source"),a=body("audit");
 const observations=[];
 const norm=x=>x.replace(/\s+/g," ").trim();
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 function between(text,start,end){const i=text.indexOf(start);if(i<0)throw Error("Missing start "+start);const j=text.indexOf(end,i+start.length);if(j<0)throw Error("Missing end "+end);return text.slice(i+start.length,j).trim();}
 const name="f_prefix_forces_nongrowing_predecessor";
 check("01","Selected source and direct provider identities",()=>["source","audit","foundation","canonical_provider","child_donor","transport_donor"].every(k=>{
  const x=input.pool[input.roles[k]],r=U.rawIdentity(U.utf8Encode(x.body,33554432));
  return r.computed_git_blob===input.roles[k]&&r.bytes===x.bytes&&r.sha256===x.sha256;
 }));
 check("02","Literal full12 source/audit type and application",()=>{
  const st=between(s,"theorem "+name," := by\n"),at=between(a,"example\n"," :=\n"),m=data("map");
  const application=between(a," :=\n","\n\n#print");
  return st===at&&st===m.header+" :\n    "+m.result&&m.arity===12&&
   JSON.stringify(m.ordered_inputs)===JSON.stringify(["n","t","hn","ht","g","f","K","M","hg","hf","hM","hWord"])&&
   application===name+" n t hn ht g f K M hg hf hM hWord"&&
   a.includes("#print axioms P196.Direct196Nongrowth.FPrefixForcedNongrowing."+name);
 });
 check("03","Exact seven donor declarations and Foundation-only transport cone",()=>{
  const copies=data("construction").copied_declarations;
  return copies.length===7&&copies.every(c=>s.includes(c.body)&&input.pool[c.source.computed_git_blob].body.includes(c.body))&&
   JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&
   body("canonical_provider").startsWith("import P196.Foundations.LychrelDigitSums\n")&&
   [s,a].every(x=>x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"))&&
   body("foundation").includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
 });
 check("04","Twenty manually assessed helpers and explicit scalar inlets",()=>{
  const names=[...s.matchAll(/^private theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]),m=data("independent_manual");
  return JSON.stringify(names)===JSON.stringify(m.helper_assessments.map(x=>x.declaration))&&names.length===20&&
   [1,2,3,4,5].every(i=>s.includes("backCarry_bounded q N "+i+" hq.2.2.1"))&&
   ["f_fifth_low_zero","f_fifth_low_one","f_fifth_back_one"].every(n=>s.includes("private theorem "+n))&&
   m.source_findings.length===0;
 });
 check("05","Same t1 canonical map and derived width",()=>{
  const publicProof=s.slice(s.indexOf(" := by\n",s.indexOf("theorem "+name)));
  return norm(publicProof).includes("canonical_next_map n (t - 1) g f K M hg hFNext")&&
   publicProof.includes("rw [f_clock t ht]")&&publicProof.includes("simpa only [nextWidth,hZero,if_pos] using hWidth")&&
   publicProof.includes("hKM.symm ▸ hM8")&&publicProof.includes("rw [hMap 1 hOneM,hMap 4 hFourM] at hPorts")&&
   s.includes("L = 5 ∨ L = 6 ∨ L = 7")&&
   !/\b(omega|native_decide|sorry|admit)\b/.test(publicProof);
 });
 check("06","All eleven correlated rows and future-bit scope",()=>{
  const m=data("map"),v=data("independent_manual");
  return JSON.stringify(m.groups)===JSON.stringify([4,5,2])&&m.rows.length===11&&
   m.rows.every((r,i)=>{const x=v.branch_rows[i];return r.F1===x.F1&&r.F4===x.F4&&JSON.stringify(r.G)===JSON.stringify(x.G)&&JSON.stringify(r.low)===JSON.stringify(x.low)&&JSON.stringify(r.back)===JSON.stringify(x.back);})&&
   m.rows[10].G[4]===14&&m.rows[10].low[4]===1&&m.rows[10].back[4]===1&&
   m.canonical_transport.map_bound==="i<M"&&m.port_application.new_caller_hypotheses===false;
 });
 check("07","Complete two-file creation text inverse",()=>{
  const v=data("inverse");
  if(v.counts.pairs!==2||v.counts.stages!==2||v.counts.positions!==2||v.counts.whole_bodies!==3)return false;
  function apply(text,edits){for(const e of edits){if(text.slice(e.position,e.position+e.delete_text.length)!==e.delete_text)throw Error("Text inverse mismatch");text=text.slice(0,e.position)+e.insert_text+text.slice(e.position+e.delete_text.length);}return text;}
  return v.pairs.every((p,i)=>{const before=v.pool[p.initial].body,after=v.pool[p.final].body,t=p.stages[0];
   return p.stages.length===1&&apply(before,t.forward)===after&&apply(after,t.reverse)===before&&
    after===body(i===0?"source":"audit")&&before==="";
  });
 });
 check("08","Preserved author history and unreplayed operations",()=>{
  const r=data("author_checks"),h=data("history"),receipt=data("author_invocation"),review=data("author_review");
  return r.summary.total===10&&r.summary.passed===10&&r.summary.failed===0&&receipt.invocation===1&&
   h.preparation.length===3&&h.preparation.every(x=>x.outcome==="ABORTED_BEFORE_DISPATCH")&&
   h.source_corrections_after_first.length===0&&review.source_history.changes_after_first===0&&
   input.comparison_invocations===0&&Object.values(input.operations).every(x=>x===0)&&
   input.disclosure.reviewer==="436";
 });
 return{schema:"P196_F_TO_G_INDEPENDENT_SOURCE_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURE",
 observations,summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 operations:{new_source_comparison:1,lean:0,native:0,predecessor_inverse:0,rank:0,model:0,old_gate_replay:0},
 qualification:"Literal source/API review with separate manual mathematics; not compilation or native admission."};
}
