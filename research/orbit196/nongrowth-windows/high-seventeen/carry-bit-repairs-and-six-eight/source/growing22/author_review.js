function review(input){
const{H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();const checks=[],ck=(name,pass)=>{if(!pass)throw Error(name);checks.push({name,pass:true});};
for(const key of["old_source","source","audit"]){U.exactPin(input[key].raw,input[key].pin,key);ck(key+" whole identity",true);}
let inverse=input.source.raw.replace(input.insert,"");for(const[from,to]of input.edits){ck("one exact changed tactic",input.source.raw.split(to).length===2);inverse=inverse.replace(to,from);}ck("whole original d887 inverse",inverse===input.old_source.raw);
const s=input.source.raw,old=input.old_source.raw,n="three_growing_two_small_nine_ten";ck("public full22 header literal",U.signature(s,n).header===U.signature(old,n).header&&U.signature(s,n).names.length===22);
ck("audit full22 application",input.audit.raw.includes(input.module+"."+n+" "+U.signature(s,n).names.join(" ")));
for(const match of old.matchAll(/private theorem (\w+)/g)){const name=match[1];if(name==="narrow_two_seven_rows")ck("changed helper full22 scalar header literal",U.signature(s,name).header===U.signature(old,name).header);else ck("unchanged private "+name,U.decl(s,name)===U.decl(old,name));}
ck("changed helper only two-way explicit finite split",input.insert==="  have hFNCases : fn=0 ∨ fn=1 := by omega\n"&&input.edits.every(([a,b])=>b===a.replace("<;> omega","<;> rcases hFNCases with hFnZero | hFnOne <;> omega")));
const sig=U.signature(s,"narrow_two_seven_rows");ck("partition follows explicit Nat bit premise",sig.binderText.includes("(_hFn : fn≤1)")&&sig.groups[0].endsWith(": Nat)"));
ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
ck("literal public body",U.decl(s,n)===U.decl(old,n));
const actual=JSON.parse(input.failed_native_result.raw);ck("native failure exact selected predecessor",actual.source.git_blob===input.old_source.pin.git_blob);ck("native failure fully charged",actual.active_seconds===input.scope.active_consumed&&actual.cleanup_seconds===input.scope.cleanup_consumed);ck("two exact scalar tactic diagnostics",actual.results[0].stdout.includes(":74:38: error: omega")&&actual.results[0].stdout.includes(":76:40: error: omega"));
return{schema:"p196-growing22-fn-bit-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,details:checks,source:input.source.pin,audit:input.audit.pin,old_review_reused:[326,16],scope:input.scope,native:0,P196:"UNDECIDED"};
}