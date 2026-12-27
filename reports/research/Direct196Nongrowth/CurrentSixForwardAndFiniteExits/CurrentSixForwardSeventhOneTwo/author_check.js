const H=new Function(input.buildInput.hashSource)();
const P=new Function(input.buildInput.parser+";return {declaration,privatePart,compact};")();
const checks=[];function check(name,ok,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
const rebuilt=new Function("input",input.builder)(input.buildInput);
check("whole source construction",rebuilt.source===input.build.source);
check("whole audit construction",rebuilt.audit===input.build.audit);
check("whole metadata construction",JSON.stringify(rebuilt.metadata)===JSON.stringify(input.build.metadata));
const source=input.build.source,audit=input.build.audit;
const dec=P.declaration(source,"theorem physical_forward_seventh_one_two");
const ad=P.declaration(audit,"example");
check("full24 public arguments",dec.args.length===24);
check("full24 audit arguments",ad.args.length===24);
check("all typed binders exact",JSON.stringify(dec.groups)===JSON.stringify(ad.groups));
check("whole result exact",dec.result===ad.result);
check("exact full application",audit.includes("physical_forward_seventh_one_two "+dec.args.join(" ")+"\n"));
check("one public endpoint",(source.match(/\ntheorem /g)||[]).length===1);
check("sole Foundation import",JSON.stringify(source.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
check("no proof escape",!/\bsorry\b|\badmit\b|^\s*axiom\s|\bnative_decide\b|\bunsafe\b/m.test(source));
check("explicit two-arm guard",P.compact(dec.groups.at(-1))===P.compact("(hBranch : (f 5=15 ∧ b 6=0) ∨ (f 5=6 ∧ b 6=9 ∧ backCarry b P 6=1))"));
check("no d admissibility premise",!dec.groups.some(g=>/Admissible.*\sd\b/.test(g)));
for(const h of input.build.metadata.copied_private_helpers){const s=P.privatePart(source,h.name),old=P.privatePart(input.buildInput.helperSource,h.name);check("literal inherited helper "+h.name,s===old);}
const prefix=[];
for(let q=0;q<=8;q++)for(let bit=0;bit<=1;bit++){prefix.push({q,bit,low:Math.floor((q+bit)/10),back:Math.floor((q+bit)/10)});check("small carry "+q+"/"+bit,Math.floor((q+bit)/10)===0);}
for(const q of[14,15])for(let bit=0;bit<=1;bit++)check("large prefix carry "+q+"/"+bit,Math.floor((q+bit)/10)===1);
for(let bit=0;bit<=1;bit++)check("E4/E5 low chain "+bit,Math.floor((4+bit)/10)===0&&Math.floor((9+Math.floor((4+bit)/10))/10)===0);
function compileResult(raw){
 let t=raw.replace(/backCarry\s+e\s+\(P\+2\)\s+(\d+)/g,(_,i)=>"s.eBack"+i)
 .replace(/backCarry\s+([bf])\s+P\s+(\d+)/g,(_,q,i)=>"s."+q+"Back"+i)
 .replace(/carry\s+e\s+(\d+)/g,(_,i)=>"s.eLow"+i)
 .replace(/\b([bfaed])\s+(\d+)/g,(_,q,i)=>"s."+q+i)
 .replace(/∧/g,"&&").replace(/∨/g,"||").replace(/≤/g,"<=").replace(/(?<![<>])=(?!=)/g,"===");
 if(/[^\s().+<>=&|0-9A-Za-z]/.test(t))throw Error("untranslated result");
 for(const id of t.match(/[A-Za-z][A-Za-z0-9]*/g)||[])if(id!=="s"&&!/^[bfaed](?:[0-9]+|Back[0-9]+|Low[0-9]+)$/.test(id))throw Error("unknown term "+id);
 return {expression:t,fn:new Function("s","return ("+t+");")};
}
const predicate=compileResult(dec.result);
function frame(f5,b6,bBack7,fBack7,aBack7,eBack7){
 const s={f5,b6,bBack7,fBack7,aBack7,eBack7,bLow6:0,a5:14,aLow6:1,aBack5:1,e4:4,e5:9,eLow5:0,eLow6:0};
 s.bLow7=Math.floor((b6+s.bLow6)/10);s.bBack6=Math.floor((b6+bBack7)/10);
 s.f6=2*b6+s.bLow6+bBack7-10*(s.bLow7+s.bBack6);
 s.fLow6=Math.floor(f5/10);s.fLow7=Math.floor((s.f6+s.fLow6)/10);
 s.fBack6=Math.floor((s.f6+fBack7)/10);s.fBack5=Math.floor((f5+s.fBack6)/10);
 s.a6=s.f6+s.fLow6+f5+s.fBack6-10*(s.fLow7+s.fBack5);
 s.aLow7=Math.floor((s.a6+s.aLow6)/10);s.aBack6=Math.floor((s.a6+aBack7)/10);
 s.e6=s.a6+s.aLow6+s.a5+s.aBack6-10*(s.aLow7+s.aBack5);
 s.eLow7=Math.floor((s.e6+s.eLow6)/10);s.eBack6=Math.floor((s.e6+eBack7)/10);s.eBack5=Math.floor((s.e5+s.eBack6)/10);
 s.d6=s.e6+s.eLow6+s.e5+s.eBack6-10*(s.eLow7+s.eBack5);
 s.guard=(f5===15&&b6===0)||(f5===6&&b6===9&&s.bBack6===1);
 return s;
}
const candidates=[],rows=[];
for(const [f5,b6]of[[15,0],[6,9]])for(let b7=0;b7<=1;b7++)for(let f7=0;f7<=1;f7++)for(let a7=0;a7<=1;a7++)for(let e7=0;e7<=1;e7++){
 const s=frame(f5,b6,b7,f7,a7,e7);candidates.push(s);if(!s.guard)continue;
 check("whole conclusion frame "+rows.length,predicate.fn(s));
 check("all row entries frame "+rows.length,["b6","f5","f6","a5","a6","e4","e5","e6","d6"].every(k=>Number.isInteger(s[k])&&0<=s[k]&&s[k]<=18));
 check("all carry bits frame "+rows.length,Object.entries(s).filter(([k])=>/(Low|Back)\d+$/.test(k)).every(([,v])=>v===0||v===1));
 rows.push(s);
}
check("all32 local branch-port candidates",candidates.length===32);
check("all24 guarded local frames",rows.length===24);
check("F15 count16",rows.filter(s=>s.f5===15).length===16);
check("F6 count8",rows.filter(s=>s.f5===6).length===8);
check("both D outcomes retained",JSON.stringify([...new Set(rows.map(s=>s.d6))].sort())==="[1,2]");
const outside=frame(6,13,1,0,0,1);
check("separate zero-zero frame preserved",outside.f6===7&&outside.a6===13&&outside.e6===9&&outside.d6===9&&!outside.guard);
check("public conclusion does not cover separate frame",!predicate.fn(outside));
return {schema:"p196-forward-one-two-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:H.textPin(source),audit:H.textPin(audit),checks,checks_count:checks.length,public_arity:24,public_result:dec.result,predicate_expression:predicate.expression,local_model:"Exhaustive carry-port overapproximation at columns5/6; all low prefix carry possibilities checked separately. No width choice, whole-word realization, actual196 occurrence, or native admission.",prefix,candidates,guarded_rows:rows,outside_guard_frame:outside,whole_build:rebuilt,qualification:"Source construction and finite necessary carry identities only. Native compile, official replay, full type and axiom audit remain pending."};