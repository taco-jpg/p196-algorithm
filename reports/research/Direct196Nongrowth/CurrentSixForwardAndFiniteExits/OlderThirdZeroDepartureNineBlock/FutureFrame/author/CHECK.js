"use strict";
const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(input.parser+";return{decl,compact,prop,spine};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[];
function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
for(const [k,s]of Object.entries(input.bodies))ck("complete input "+k,JSON.stringify(pin(s))===JSON.stringify(input.pins[k]),pin(s));
const s=input.bodies.source,a=input.bodies.audit,old=input.bodies.parent;
const oldFooter=input.names.slice(0,2).map(n=>"#print axioms "+n+"\n").join("")+"end "+input.module+"\n";
ck("exact old footer",old.endsWith(oldFooter));
const prefix=old.slice(0,-oldFooter.length);
const rebuilt=prefix+input.fragments.helper+input.fragments.wrapper+input.fragments.current+
 input.names.map(n=>"#print axioms "+n+"\n").join("")+"end "+input.module+"\n";
ck("whole source reconstruction",rebuilt===s);
ck("complete parent source prefix",s.startsWith(prefix));
ck("whole inverse to full30+48",s.slice(0,prefix.length)+oldFooter===old);
const ds=input.names.map(n=>P.decl(s,"theorem "+n));
const chunks=a.split(/\n(?=example )/).filter(c=>c.startsWith("example "));
ck("four full public endpoints",(s.match(/^theorem /gm)||[]).length===4);
ck("four full audit examples",chunks.length===4);
for(let i=0;i<4;i++){
 const d=ds[i],e=P.decl(chunks[i],"example");
 ck("exact arity "+i,d.names.length===input.arities[i],d.names);
 ck("complete literal audit domain "+i,P.compact(d.domain)===P.compact(e.domain));
 ck("complete literal audit conclusion "+i,P.compact(d.result)===P.compact(e.result));
 ck("complete public application "+i,P.compact(e.body)===P.compact("by exact "+input.module+"."+input.names[i]+" "+d.names.join(" ")));
 ck("source axiom query "+i,s.includes("#print axioms "+input.names[i]));
 ck("audit axiom query "+i,a.includes("#print axioms "+input.module+"."+input.names[i]));
}
for(let i=0;i<2;i++)ck("unchanged old header "+i,P.decl(old,"theorem "+input.names[i]).header===ds[i].header);
ck("same full48 domain",P.compact(ds[2].domain)===P.compact(ds[1].domain));
const wrapped=P.prop(ds[2].result);
ck("whole parent result retained",wrapped.kind==="and"&&P.compact(wrapped.left.raw)===P.compact(ds[1].result));
ck("same48 exact parent call",ds[2].body.includes("physical_zero_zero_nine_block "+ds[2].names.join(" ")));
const fields=P.spine(P.prop(ds[1].result));
for(const [name,i,type]of [["hB6",3,"b 6=13"],["hF6",4,"f 6=7"],["hB7",8,"b 7=9"],["hBBack8",12,"backCarry b (N+1) 8=1"],["hF8",19,"f 8=0"]]){
 ck("exact old-field type "+name,P.compact(fields[i].raw)===P.compact(type));
 ck("exact old-field projection "+name,ds[2].body.includes("have "+name+" : "+type+" := hOld"+".2".repeat(i)+".1"));
}

ck("F7 derived without new premise",!ds[2].domain.includes("f 7=0")&&ds[2].body.includes("ng_nine_one_low b (N+1) 7")&&ds[2].body.includes("(hBF 7 (by omega)).symm.trans hBNine.1"));
ck("same future helper arguments",ds[2].body.includes("future_zero_pair_frame f a e (N+1) hf ha he")&&ds[2].body.includes("hFGrow hAGrow hFA hAE hF5 hF6 hF7 hF8 hA5 hEBack6"));
ck("current point explicit low6 guard",ds[3].domain.includes("(hELow6 : carry e 6=0)"));
ck("current point explicit E5 guard",ds[3].domain.includes("(hE5 : e 5=9)"));
ck("current point actual growth map",ds[3].domain.includes("(hGrow : carry e L=1)")&&ds[3].domain.includes("(hED : ∀ i, i < L+1 → nextColumns e L i=d i)"));
ck("current point all three columns",P.compact(ds[3].result)==="d6=9∧d7=1∧d8=9");
ck("Foundation-only source",(s.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("no holes or custom axioms",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
 ck("unchanged option "+opt,s.includes("set_option "+opt)&&a.includes("set_option "+opt));
const audit="import "+input.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\n\n"+
 ds.map((d,i)=>"example "+d.domain+" :\n    "+d.result+" := by\n  exact "+input.module+"."+input.names[i]+" "+d.names.join(" ")+"\n").join("\n")+
 input.names.map(n=>"\n#print axioms "+input.module+"."+n).join("")+"\n";
ck("whole literal audit reconstruction",audit===a);
function row(q,lo6,inner9){
 const low={6:lo6},back={9:inner9};
 for(let i=8;i>=5;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
 for(let i=6;i<=8;i++)low[i+1]=Math.floor((q[i]+low[i])/10);
 const next={};for(let i=6;i<=8;i++)next[i]=(q[i]+low[i])%10+(q[i-1]+back[i])%10;
 return{q,low,back,next};
}
const rows=[];
for(let fi=0;fi<=1;fi++)for(let ai=0;ai<=1;ai++)for(let ei=0;ei<=1;ei++)for(let el=0;el<=1;el++){
 const F=row({5:6,6:7,7:0,8:0},0,fi);
 const A=row({5:14,6:F.next[6],7:F.next[7],8:F.next[8]},1,ai);
 const E=row({5:9,6:A.next[6],7:A.next[7],8:A.next[8]},el,ei);
 const id=rows.length;
 ck("actual future values "+id,JSON.stringify([A.q[6],A.q[7],A.q[8],E.q[6],E.q[7],E.q[8]])==="[13,7,0,9,11,7]",{fi,ai,ei,el});
 ck("actual future carries "+id,E.back[6]===1&&E.back[7]===1&&E.back[8]===0&&E.low[8]===1&&E.low[9]===0);
 if(el===0)ck("current nine-one-nine "+id,JSON.stringify([E.next[6],E.next[7],E.next[8]])==="[9,1,9]");
 else ck("explicit missing-low-cut contrast "+id,JSON.stringify([E.next[6],E.next[7],E.next[8]])==="[0,2,9]");
 rows.push({fi,ai,ei,el,F,A,E});
}

const findings=[
 "The complete previous full30/full48 module prefix is unchanged.",
 "The added same48 endpoint preserves its entire prior conclusion as the first conjunct.",
 "All five parent projections are checked against the complete parsed conjunction.",
 "F7=0 is derived from B7=9 and reflected carry8, not added to the public domain.",
 "The private future lemma uses the same F/A/E witnesses and growing widths.",
 "Actual F coefficients7/0/0 at6/7/8 force A coefficients13/7/0.",
 "Actual A growth forces E coefficients9/11/7 with the stated low/reflected cuts.",
 "The current full13 point keeps E5=9, E-low6=0 and E-back6=1 explicit.",
 "Under those guards the actual E-to-D map gives D6/7/8=9/1/9.",
 "The E-low6=1 contrast gives0/2/9, preserving why the low guard cannot be dropped.",
 "All sixteen local carry choices use output remainders independently of the Lean balance proofs.",
 "No global orbit, unconditional nine-tail recurrence or actual196 exclusion is claimed.",
 "Both M8 alternatives remain inside the retained full48 parent.",
 "All four public types and axiom queries appear in the literal expanded audit.",
 "All source and audit bytes reconstruct from the frozen parent and added fragments.",
 "Native compile, replay and audit remain pending."
];
return {schema:"zero-zero-future-frame-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,source:pin(s),audit:pin(a),input_pins:input.pins,
 checks,check_count:checks.length,findings,finding_count:findings.length,complete_local_states:rows,local_state_count:rows.length,native:{compile:false,replay:false,audit:false}};
