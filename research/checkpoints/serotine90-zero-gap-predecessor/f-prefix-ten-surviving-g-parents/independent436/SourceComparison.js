"use strict";
function observeTenGPeer436(input,U){
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r)),s=body("source"),a=body("audit"),m=data("map"),core=data("core_operand_map");
 const observations=[],norm=x=>x.replace(/\s+/g," ").trim(),name="f_prefix_ten_surviving_g_parents";
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 function between(text,start,end){const i=text.indexOf(start);if(i<0)throw Error("Missing start "+start);const j=text.indexOf(end,i+start.length);if(j<0)throw Error("Missing end "+end);return text.slice(i+start.length,j).trim();}
 check("01","Exact new pair and supplier interface bodies",()=>["source","audit","core_source","core_audit","certificate_source","certificate_audit","prefix_provider"].every(k=>{
  const x=input.pool[input.roles[k]],r=U.rawIdentity(U.utf8Encode(x.body,33554432));return r.computed_git_blob===input.roles[k]&&r.bytes===x.bytes&&r.sha256===x.sha256;
 }));
 check("02","Full12 audit and entire eleven-case first conjunct",()=>{
  const st=between(s,"theorem "+name," := by\n"),at=between(a,"example\n"," :=\n");
  return st===at&&st===m.header+" :\n    "+m.result&&
   m.header===core.header.replace("(ht : 1 ≤ t)","(ht : 10 ≤ t)")&&
   m.retained_first_conjunct===core.result&&m.result.startsWith("("+core.result+") ∧\n    wordPrefix")&&
   m.arity===12&&between(a," :=\n","\n\n#print")===name+" n t hn ht g f K M hg hf hM hWord"&&
   a.includes("#print axioms P196.Direct196Nongrowth.FPrefixTenSurvivingGParents."+name);
 });
 check("03","Only new one-Nat clock and exact full12/full8 calls",()=>{
  const privates=[...s.matchAll(/^private theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]);
  const expected="private theorem preceding_age (t : Nat) (ht : 10 ≤ t) :\n    1 ≤ t ∧ 9 ≤ t - 1 := by\n  omega";
  const c1="P196.Direct196Nongrowth.FPrefixForcedNongrowing.f_prefix_forces_nongrowing_predecessor",
        c2="P196.Direct196Nongrowth.GFourteenRankEightCertificate.numeric_after_nine_no_g_fourteen";
  const proof=s.slice(s.indexOf(" := by\n",s.indexOf("theorem "+name)));
  return JSON.stringify(privates)===JSON.stringify(["preceding_age"])&&s.includes(expected)&&
   norm(proof).includes(c1+" n t hn hTime.1 g f K M hg hf hM hWord")&&
   norm(proof).includes(c2+" n (t - 1) hn hTime.2 g K hg hK5")&&
   s.split(c1).length===2&&s.split(c2).length===2&&
   proof.includes("Nat.le_trans (by decide : 5 ≤ 8) hWhole.1")&&
   !/\b(omega|native_decide|sorry|admit)\b/.test(proof);
 });
 check("04","Exact surviving sixteen-arm fields and definitional word join",()=>{
  const fields=["columnSum f M 4 = 9",...[[0,6],[1,8],[2,2],[3,4],[4,9]].map(([i,v])=>"(columnSum g K) "+i+" = "+v),
   ...[1,2,3,4,5].map(i=>"carry (columnSum g K) "+i+" = 0"),
   ...[[1,0],[2,0],[3,0],[4,1],[5,1]].map(([i,v])=>"backCarry (columnSum g K) K "+i+" = "+v)];
  return m.conditional_field_count===16&&norm(m.returned_conditional_result)===fields.join(" ∧ ")&&
   s.includes("refine ⟨hWhole,hNo,?_⟩")&&s.includes("hSeven.1.symm.trans hF16")&&
   norm(s).includes("exact ⟨hF4,hG0,hG1,hG2,hG3,hG4, hLowOne,hLowTwo,hLowThree,hLowFour,hLowFive, hBackOne,hBackTwo,hBackThree,hBackFour,hBackFive⟩")&&
   s.includes("rw [hG0,hG1,hG2,hG3,hG4]")&&
   body("prefix_provider").includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&
   [s,a].every(x=>x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization")&&x.includes("open SevenColumnProjection"));
 });
 check("05","Exact new source/audit creation inverse",()=>{
  const v=data("inverse");
  if(v.counts.pairs!==2||v.counts.stages!==2||v.counts.positions!==2||v.counts.whole_bodies!==3)return false;
  function apply(text,edits){for(const e of edits){if(text.slice(e.position,e.position+e.delete_text.length)!==e.delete_text)throw Error("Text inverse mismatch");text=text.slice(0,e.position)+e.insert_text+text.slice(e.position+e.delete_text.length);}return text;}
  return v.pairs.every((p,i)=>{const before=v.pool[p.initial].body,after=v.pool[p.final].body,t=p.stages[0];
   return p.stages.length===1&&before===""&&after===body(i===0?"source":"audit")&&apply(before,t.forward)===after&&apply(after,t.reverse)===before;
  });
 });
 check("06","Qualified prior assurance and complete new author history",()=>{
  const c=data("author_checks"),h=data("history"),r=data("certificate_peer_review");
  return c.summary.total===6&&c.summary.passed===6&&c.summary.failed===0&&
   h.selected_changes_after_first.length===0&&h.preparation.length===2&&h.preparation.every(x=>x.outcome==="ABORTED_BEFORE_DISPATCH")&&
   r.comparison.first_summary.passed===16&&r.comparison.first_summary.failed===1&&r.comparison.focused_summary.passed===5&&r.comparison.corrected_main_invocations===0&&
   input.comparison_invocations===0&&Object.values(input.operations).every(x=>x===0);
 });
 return{schema:"P196_TEN_G_INDEPENDENT_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_NEW_COMPOSITION_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURE",observations,
 summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 operations:{new_source_comparison:1,lean:0,native:0,rank:0,inverse_evaluation:0,old_gate_replay:0},
 qualification:"Only the new source composition and text inverse are checked; no supplier theorem or certificate is executed."};
}
