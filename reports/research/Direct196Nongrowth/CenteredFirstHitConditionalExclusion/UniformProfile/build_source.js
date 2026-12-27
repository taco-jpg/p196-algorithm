function buildUniformCenter(I) {
"use strict";
const P=JSON.parse(I.profile_input_raw), checks=[];
const ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
ck("exact profile authority",H.textPin(I.profile_input_raw).git_blob==="f282e42cb09e41f4cb24dcae2d6309fe426217d7");
ck("exact Foundation authority",H.textPin(I.foundation_raw).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
ck("cut domain thirteen",P.domain_min===13);
ck("all four starting cases",JSON.stringify(P.cases.map(c=>[c.f4,c.f5]))===JSON.stringify([[8,6],[8,15],[17,6],[17,15]]));
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]], plus=(x,n)=>[x[0],x[1]+n], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1], key=x=>x.join(",");
const val=(x,c)=>x[0]*c+x[1];
const geAll=(x,y)=>{const d=sub(x,y);return d[0]>=0&&val(d,13)>=0;};
function ex(x){
 if(x[0]===0){if(x[1]<0)throw Error("negative constant endpoint");return String(x[1]);}
 let t=x[0]===1?"cut":x[0]+" * cut";
 if(x[1]>0)t+=" + "+x[1];else if(x[1]<0)t+=" - "+(-x[1]);
 return t;
}
function segs(p){
 let at=[0,0],out=[];
 const item=(value,len)=>{const end=add(at,len);out.push({lo:at,end,value});at=end;};
 p.prefix.forEach(v=>item(v,[0,1]));
 item(p.left.value,[1,p.left.count_offset]);
 p.middle.forEach(v=>item(v,[0,1]));
 item(p.right.value,[1,p.right.count_offset]);
 p.suffix.forEach(v=>item(v,[0,1]));
 return {items:out,length:at};
}
function merged(a){
 const out=[];
 for(const s of a){const p=out.at(-1);if(p&&p.value===s.value&&eq(p.end,s.lo))p.end=s.end;else out.push({...s});}
 return out;
}
function definition(name,ss,params=""){
 const ar=merged(ss),lines=["private def "+name+" (cut"+(params?" "+params:"")+" i : Nat) : Nat :="];
 for(const s of ar)lines.push("  if i < "+ex(s.end)+" then "+s.value+" else");
 lines.push("  0");return lines.join("\n")+"\n";
}
function boundaries(arr,L,label){
 const unique=[...new Map(arr.map(x=>[key(x),x])).values()],inside=[];
 for(const x of unique){
  if(geAll([0,0],x)||geAll(x,L))continue;
  ck(label+" bounded breakpoint "+key(x),geAll(x,[0,0])&&geAll(L,x),{breakpoint:x,width:L});
  inside.push(x);
 }
 inside.sort((a,b)=>val(a,13)-val(b,13)||a[0]-b[0]||a[1]-b[1]);
 for(let n=1;n<inside.length;n++)ck(label+" uniform breakpoint order "+n,geAll(inside[n],inside[n-1]),{left:inside[n-1],right:inside[n]});
 return inside;
}
function splitProof(bs,defs,indent="  "){
 const step="simp (disch := omega) only ["+defs.join(", ")+", if_pos, if_neg] <;> decide";
 let s="";
 for(let j=0;j<bs.length;j++)s+=indent+"by_cases h"+j+" : i < "+ex(bs[j])+"\n"+indent+"· "+step+"\n";
 return s+indent+step+"\n";
}
const rows=[],byName=new Map();
for(const c of P.cases){
 ck("eight rows "+c.f4+"/"+c.f5,c.profiles.length===8);
 for(const r of c.profiles){
  const n=r.row==="F"?"F_"+c.f4+"_"+c.f5:r.row+"_"+c.f5;
  if(byName.has(n)){ck("literal shared profile "+n,JSON.stringify(byName.get(n).raw)===JSON.stringify(r));continue;}
  const q=segs(r.q),a=segs(r.carry),row={name:n,raw:r,q:q.items,a:a.items,L:[2,r.width_delta],grow:r.grow,qName:"word_"+n,aName:"trace_"+n};
  ck(n+" full coefficient length",eq(q.length,row.L));
  ck(n+" full carry length",eq(a.length,plus(row.L,1)));
  ck(n+" all coefficient values bounded",q.items.every(x=>Number.isInteger(x.value)&&0<=x.value&&x.value<=18));
  ck(n+" all trace values bits",a.items.every(x=>x.value===0||x.value===1));
  rows.push(row);byName.set(n,row);
 }
}
ck("eighteen unique profiles",rows.length===18);
const module="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile";
const ns="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile";
let source="import P196.Direct196Nongrowth.Foundation\n\n";
source+="/- Uniform symbolic centered-family transition certificate. Every interval proof is\n   over arbitrary cut >= 13. The discovery and interval DATA are provenance only;\n   Lean proves the actual carries and nextColumns identities independently. -/\n\n";
source+="namespace "+ns+"\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\n\n";
source+="set_option maxRecDepth 4000\nset_option maxHeartbeats 8000000\n\n";
const start=[
 {lo:[0,0],end:[0,1],value:18},{lo:[0,1],end:[0,2],value:16},
 {lo:[0,2],end:[0,3],value:13},{lo:[0,3],end:[0,4],value:5},
 {lo:[0,4],end:[0,5],value:"a"},{lo:[0,5],end:[0,6],value:"b"},
 {lo:[0,6],end:[1,0],value:9},{lo:[1,0],end:[1,1],value:16},
 {lo:[1,1],end:[2,-5],value:9},{lo:[2,-5],end:[2,-4],value:"b"},
 {lo:[2,-4],end:[2,-3],value:"a"},{lo:[2,-3],end:[2,-2],value:5},
 {lo:[2,-2],end:[2,-1],value:13},{lo:[2,-1],end:[2,0],value:16},
 {lo:[2,0],end:[2,1],value:18}
];
source+=definition("startWord",start,"a b")+"\n";
for(const r of rows){
 if(r.raw.row==="F"){
  const [_,a,b]=r.name.split("_");
  const expected=start.map(x=>({...x,value:x.value==="a"?Number(a):x.value==="b"?Number(b):x.value}));
  ck(r.name+" literal start profile",JSON.stringify(r.q)===JSON.stringify(expected));
  source+="private def "+r.qName+" (cut i : Nat) : Nat := startWord cut "+a+" "+b+" i\n\n";
 }else source+=definition(r.qName,r.q)+"\n";
 source+=definition(r.aName,r.a)+"\n";
}
source+="private theorem startWord_symmetric (cut a b i : Nat)\n    (hCut : 13 ≤ cut) (hi : i < 2 * cut + 1) :\n    startWord cut a b (2 * cut - i) = startWord cut a b i := by\n";
source+=splitProof(boundaries(start.flatMap(s=>[s.end,sub([2,1],s.end)]),[2,1],"start symmetry"),["startWord"])+"\n";
source+=I.helpers_source;
const counts={recurrence_regions:0,transition_regions:0,profiles:rows.length,edges:0};
for(const r of rows){
 const defs=[r.qName,r.aName,...(r.raw.row==="F"?["startWord"]:[])];
 const bs=boundaries([...r.q.map(s=>s.end),...r.a.flatMap(s=>[s.end,plus(s.end,-1)])],r.L,r.name+" recurrence");
 counts.recurrence_regions+=bs.length+1;
 source+="private theorem recurrence_"+r.name+" (cut i : Nat) (hCut : 13 ≤ cut)\n";
 source+="    (hi : i < "+ex(r.L)+") :\n    "+r.aName+" cut (i + 1) = ("+r.qName+" cut i + "+r.aName+" cut i) / 10 := by\n";
 source+=splitProof(bs,defs)+"\n";
 source+="private theorem carry_"+r.name+" (cut : Nat) (hCut : 13 ≤ cut) :\n    ∀ i, i ≤ "+ex(r.L)+" → carry ("+r.qName+" cut) i = "+r.aName+" cut i := by\n";
 source+="  have hZero : "+r.aName+" cut 0 = 0 := by\n    simp (disch := omega) only ["+r.aName+", if_pos, if_neg]\n";
 source+="  have hStep : ∀ i, i < "+ex(r.L)+" →\n      "+r.aName+" cut (i + 1) = ("+r.qName+" cut i + "+r.aName+" cut i) / 10 :=\n    fun i hi => recurrence_"+r.name+" cut i hCut hi\n";
 source+="  intro i hi\n  exact (forward_trace_unique ("+r.qName+" cut) ("+r.aName+" cut) ("+ex(r.L)+") hZero hStep i hi).symm\n\n";
 source+="private theorem last_"+r.name+" (cut : Nat) (hCut : 13 ≤ cut) :\n    carry ("+r.qName+" cut) ("+ex(r.L)+") = "+r.grow+" := by\n";
 source+="  rw [carry_"+r.name+" cut hCut _ (Nat.le_refl _)]\n  simp (disch := omega) only ["+r.aName+", if_pos, if_neg]\n\n";
 source+="private theorem width_"+r.name+" (cut : Nat) (hCut : 13 ≤ cut) :\n    nextWidth ("+r.qName+" cut) ("+ex(r.L)+") = "+ex(plus(r.L,r.grow))+" := by\n";
 source+="  simp only [nextWidth, last_"+r.name+" cut hCut, Nat.one_ne_zero, if_true, if_false] <;> omega\n\n";
 if(r.raw.row==="S")continue;
 const nextIndex=["F","A","E","D","U","R","Q","S"].indexOf(r.raw.row)+1;
 const b=r.raw.row==="F"?Number(r.name.split("_")[2]):Number(r.name.split("_")[1]);
 const n=byName.get(["F","A","E","D","U","R","Q","S"][nextIndex]+"_"+b);
 ck(r.name+" exact next width",eq(plus(r.L,r.grow),n.L));
 const nl=n.L;
 const db=[...r.q.map(s=>s.end),...r.a.map(s=>s.end)];
 const tbs=boundaries([...db,...db.map(e=>sub(nl,e)),...n.q.map(s=>s.end),r.L,sub(nl,r.L)],nl,r.name+" transition");
 counts.transition_regions+=tbs.length+1;counts.edges++;
 source+="private theorem next_"+r.name+" (cut i : Nat) (hCut : 13 ≤ cut)\n    (hi : i < "+ex(nl)+") :\n";
 source+="    nextColumns ("+r.qName+" cut) ("+ex(r.L)+") i = "+n.qName+" cut i := by\n";
 source+="  have hLast := last_"+r.name+" cut hCut\n";
 source+="  have hOutput : ∀ j, j < "+ex(r.L)+" →\n      output ("+r.qName+" cut) j = ("+r.qName+" cut j + "+r.aName+" cut j) % 10 := by\n";
 source+="    intro j hj\n    simp only [output, carry_"+r.name+" cut hCut j (by omega)]\n";
 if(r.grow===0){
  source+="  have hr : "+ex(plus(nl,-1))+" - i < "+ex(r.L)+" := by omega\n";
  source+="  have hind : ("+ex(r.L)+") - 1 - i = "+ex(plus(nl,-1))+" - i := by omega\n";
  source+="  simp only [nextColumns, hLast, if_true, columnSum, reflected, hind]\n";
  source+="  rw [hOutput i (by omega), hOutput ("+ex(plus(nl,-1))+" - i) hr]\n";
 }else{
  source+="  have hExtended : ∀ j, extended ("+r.qName+" cut) ("+ex(r.L)+") j =\n      if j < "+ex(r.L)+" then ("+r.qName+" cut j + "+r.aName+" cut j) % 10 else 1 := by\n";
  source+="    intro j\n    by_cases hj : j < "+ex(r.L)+"\n";
  source+="    · simp only [extended, hj, if_true, hOutput j hj]\n";
  source+="    · simp only [extended, hj, if_false, hLast]\n";
  source+="  have hind : ("+ex(r.L)+") + 1 - 1 - i = "+ex(plus(nl,-1))+" - i := by omega\n";
  source+="  simp only [nextColumns, hLast, Nat.one_ne_zero, if_false, columnSum, reflected, hind]\n";
  source+="  rw [hExtended i, hExtended ("+ex(plus(nl,-1))+" - i)]\n";
 }
 source+=splitProof(tbs,[r.qName,r.aName,n.qName,...(r.raw.row==="F"?["startWord"]:[])])+"\n";
}
const widths="[2 * cut + 1, 2 * cut + 2, 2 * cut + 3, 2 * cut + 4,\n      2 * cut + 4, 2 * cut + 4, 2 * cut + 4, 2 * cut + 5]";
const state=t=>"(iterPairs f (2 * cut + 1) "+t+")";
const widthList="["+Array.from({length:8},(_,t)=>state(t)+".1").join(",\n      ")+"]";
const clockList="["+Array.from({length:8},(_,t)=>"carry "+state(t)+".2 "+state(t)+".1").join(",\n      ")+"]";
const common=widthList+" = "+widths+" ∧\n    "+clockList+" = [1, 1, 1, 0, 0, 0, 1, 0]";
for(const c of P.cases){
 const names=["F_"+c.f4+"_"+c.f5,...["A","E","D","U","R","Q","S"].map(n=>n+"_"+c.f5)];
 const sr=byName.get("S_"+c.f5),center=c.f5===6?12:8,carry=c.f5===6?1:0,localI=c.f5===6?6:8,localV=c.f5===6?13:8;
 source+="private theorem chain_"+c.f4+"_"+c.f5+" (f : Nat → Nat) (cut : Nat)\n";
 source+="    (hCut : 13 ≤ cut)\n    (hInitial : ∀ i, i < 2 * cut + 1 → f i = startWord cut "+c.f4+" "+c.f5+" i) :\n";
 source+="    "+common+" ∧\n    "+state(7)+".2 (cut + 2) = "+center+" ∧\n    carry "+state(7)+".2 (cut + 2) = "+carry+" ∧\n    "+state(7)+".2 "+localI+" = "+localV+" := by\n";
 source+="  have hF : Matches "+state(0)+" (2 * cut + 1) (word_"+names[0]+" cut) := ⟨rfl, hInitial⟩\n";
 for(let t=1;t<8;t++){
  const prev=byName.get(names[t-1]),r=byName.get(names[t]);
  source+="  have h"+r.raw.row+" : Matches "+state(t)+" ("+ex(r.L)+") ("+r.qName+" cut) :=\n";
  source+="    advance_match f (2 * cut + 1) "+(t-1)+" ("+ex(prev.L)+") ("+ex(r.L)+")\n      ("+prev.qName+" cut) ("+r.qName+" cut) h"+prev.raw.row+"\n      (width_"+prev.name+" cut hCut) (fun i hi => next_"+prev.name+" cut i hCut hi)\n";
 }
 for(let t=0;t<8;t++){
  const r=byName.get(names[t]);
  source+="  have hClock"+t+" : carry "+state(t)+".2 "+state(t)+".1 = "+r.grow+" :=\n";
  source+="    matched_clock "+state(t)+" ("+ex(r.L)+") "+r.grow+" ("+r.qName+" cut) h"+r.raw.row+" (last_"+r.name+" cut hCut)\n";
 }
 source+="  have hSCenter : "+sr.qName+" cut (cut + 2) = "+center+" := by\n    simp (disch := omega) only ["+sr.qName+", if_pos, if_neg]\n";
 source+="  have hSLocal : "+sr.qName+" cut "+localI+" = "+localV+" := by\n    simp (disch := omega) only ["+sr.qName+", if_pos, if_neg]\n";
 source+="  have hSCarry : carry ("+sr.qName+" cut) (cut + 2) = "+carry+" := by\n";
 source+="    rw [carry_"+sr.name+" cut hCut (cut + 2) (by omega)]\n    simp (disch := omega) only ["+sr.aName+", if_pos, if_neg]\n";
 source+="  refine ⟨?_, ?_, ?_, ?_, ?_⟩\n";
 source+="  · simp only ["+["F","A","E","D","U","R","Q","S"].map(n=>"h"+n+".1").join(", ")+"]\n";
 source+="  · simp only ["+Array.from({length:8},(_,t)=>"hClock"+t).join(", ")+"]\n";
 source+="  · exact (hS.2 (cut + 2) (by omega)).trans hSCenter\n";
 source+="  · exact (matched_carry "+state(7)+" (2 * cut + 5) (cut + 2) ("+sr.qName+" cut) hS (by omega)).trans hSCarry\n";
 source+="  · exact (hS.2 "+localI+" (by omega)).trans hSLocal\n\n";
}
const endpoint="centered_four_family_seven_steps";
source+="/-- Exact arbitrary-width future of the centered F family. The two f 5\n    alternatives remain correlated with both the final center and local ports. -/\n";
source+="theorem "+endpoint+" (f : Nat → Nat) (cut : Nat)\n";
source+="    (hf : Admissible (2 * cut + 1) f) (hCut : 13 ≤ cut)\n";
source+="    (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13)\n";
source+="    (h3 : f 3 = 5) (h4 : f 4 = 8 ∨ f 4 = 17)\n";
source+="    (h5 : f 5 = 6 ∨ f 5 = 15)\n";
source+="    (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9)\n";
source+="    (hCenter : f cut = 16) :\n    "+common+" ∧\n";
source+="    ((f 5 = 6 ∧ "+state(7)+".2 (cut + 2) = 12 ∧\n      carry "+state(7)+".2 (cut + 2) = 1 ∧ "+state(7)+".2 6 = 13) ∨\n";
source+="     (f 5 = 15 ∧ "+state(7)+".2 (cut + 2) = 8 ∧\n      carry "+state(7)+".2 (cut + 2) = 0 ∧ "+state(7)+".2 8 = 8)) := by\n";
source+="  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5\n";
for(const c of P.cases){
 source+="  · have hInitial := initial_agrees f cut "+c.f4+" "+c.f5+" hf hCut h0 h1 h2 h3 h4 h5 hNine hCenter\n";
 source+="    obtain ⟨hWidths, hClocks, hCenterS, hCarryS, hLocalS⟩ := chain_"+c.f4+"_"+c.f5+" f cut hCut hInitial\n";
 source+="    exact ⟨hWidths, hClocks, "+(c.f5===6?"Or.inl":"Or.inr")+" ⟨h5, hCenterS, hCarryS, hLocalS⟩⟩\n";
}
source+="\nend "+ns+"\n";
const sig=U.signature(source,endpoint);
ck("public twelve arguments",sig.names.length===12,{names:sig.names});
ck("one public theorem",source.split("\n").filter(x=>x.startsWith("theorem ")).length===1);
ck("Foundation only",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.Foundation");
ck("ordinary proof without placeholders or native evaluation",!/\bsorry\b|\badmit\b|\bnative_decide\b|\baxiom\s|\bunsafe\s/.test(source));
ck("all four private chains retained",P.cases.every(c=>source.includes("private theorem chain_"+c.f4+"_"+c.f5)));
ck("existing carry uniqueness used once per profile",(source.match(/forward_trace_unique/g)||[]).length===18);
ck("unbounded linear partitions, no cut samples",!source.includes("cut = 13 ∨"));
const fullName=ns+"."+endpoint;
const fullType="∀ "+sig.binderText.trim()+",\n    "+sig.returnType.trim();
const audit="import "+module+"\n\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen "+ns+"\n\nexample : "+fullType+" := @"+fullName+"\n\n#print axioms "+fullName+"\n";
const metadata={
 schema:"p196-source-endpoints-v1",module,source_path:"GroupThreeCenteredFutureProfile.lean.txt",audit_path:"ImportedAudit.lean.txt",
 source:H.textPin(source),audit:H.textPin(audit),full_endpoints:1,
 endpoints:[{name:endpoint,fully_qualified_name:fullName,arguments:12,argument_names:sig.names,complete_type:fullType}],
 imports:["P196.Direct196Nongrowth.Foundation"],status:"SOURCE_ONLY; NATIVE_PENDING",
 domain:"Every natural cut >= 13 and the complete admissible centered F word; no actual196 occurrence or first-hit premise.",
 result:"Same exact iterPairs chain, all eight widths and carries, f5-correlated S center/carry and local ports."
};
const proof={
 schema:"p196-uniform-center-proof-construction-v1",
 profile_authority:H.textPin(I.profile_input_raw),foundation_authority:H.textPin(I.foundation_raw),
 unique_profiles:counts.profiles,profile_edges:counts.edges,
 recurrence_regions:counts.recurrence_regions,transition_regions:counts.transition_regions,
 proof_method:[
 "Every breakpoint order is an affine inequality for all cut>=13.",
 "Lean splits each actual index into the complete breakpoint partition and proves each scalar recurrence/next-column identity.",
 "Foundation forward_trace_unique identifies every explicit trace with the actual recursive carry.",
 "Pointwise finite-word transport preserves arbitrary irrelevant infinite tails.",
 "Seven applications of advance_match bind the same iterPairs states.",
 "No sampled width or DATA verdict occurs as a Lean assumption."
 ],
 source:H.textPin(source),audit:H.textPin(audit),public_domain_unchanged_from_announced_interface:true,
 symbolic_data_only_provenance:I.authority
};
const report={schema:"p196-uniform-center-source-author-review-v1",status:"AUTHOR_SOURCE_DATA_CHECKS_ONLY",passed:checks.every(c=>c.passed),checks,findings:[
 "Foundation-only new full1 / twelve arguments.",
 "Admissibility supplies the reflected half of the initial word.",
 "All four F4/F5 cases remain, with common post-A profiles.",
 "The complete carry trace is proved by existing Foundation uniqueness.",
 "Every transition uses the actual nextColumns definition.",
 "Only values inside the current finite width are transported.",
 "All eight widths and overflow bits are returned.",
 "Scenter cut+2 is 12 with carry1 under F5=6.",
 "Scenter cut+2 is 8 with carry0 under F5=15.",
 "Additional local ports are S6=13 / S8=8 respectively.",
 "No guard, actual196, first-hit, or palindrome conclusion is asserted.",
 "Native elaboration and independent source review remain pending."
 ],counts,source:H.textPin(source),audit:H.textPin(audit),native:false,graph_search:false,old_producer_replay:false};
return {source,audit,metadata:U.json(metadata),proof:U.json(proof),report:U.json(report)};
}
