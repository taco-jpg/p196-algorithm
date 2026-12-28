function reviewNextPortsScalarRepair(input){
const{H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" whole held identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
const old=input.files.original.raw,s=input.files.source.raw,a=input.files.audit.raw;
ck("literal imported audit",a===input.files.original_audit.raw);
for(const[n,arity]of[["ten_zero_nine_ten_ports",25],["low_one_three_high_small_profiles",23]]){
 const x=U.signature(s,n),y=U.signature(old,n);ck(n+" literal full interface",x.header===y.header&&x.names.length===arity);
 ck(n+" exact audit application",a.includes(input.module+"."+n+" "+x.names.join(" ")));
 ck(n+" no public omega",!U.decl(s,n).includes("omega"));
}
for(const n of["back_bit","nongrowing_balance","column_constraints"])ck("literal established primitive "+n,U.decl(s,n)===U.decl(old,n));
for(const[n,arity]of[["narrow_ten_zero_ports",20],["narrow_high_small_profiles",21]]){const z=U.signature(s,n);ck(n+" full Nat scalar arity",z.names.length===arity);ck(n+" no function or carry premise",!z.binderText.includes("→")&&!z.binderText.includes("carry"));ck(n+" warning-safe propositions",z.groups.filter(g=>!g.includes(": Nat")).every(g=>g.trim().startsWith("(_")));}
let restored=s.replace(input.scalars,"");
for(const[n,endMark]of[["low_one_three_high_small_profiles","\n\n#print axioms"],["ten_zero_nine_ten_ports","\n\ntheorem low_one_three_high_small_profiles"]]){
 const os=old.indexOf("theorem "+n),oa=old.indexOf(" := by",os),oe=old.indexOf(endMark,oa);
 const st=restored.indexOf("theorem "+n),at=restored.indexOf(" := by",st),en=restored.indexOf(endMark,at);
 ck(n+" exact change boundaries",os>=0&&oa>=0&&oe>=0&&st>=0&&at>=0&&en>=0);
 restored=restored.slice(0,at+4)+old.slice(oa+4,oe)+restored.slice(en);
}
ck("whole source inverse exact",restored===old);
ck("Foundation-only context",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
ck("all four next reflected carries retained",["k","j","c","b"].every(v=>s.includes("(backCarry "+v+" L (i+1))")));
ck("new linear implication count",input.linear.implications===8);
ck("all new negated clauses closed",input.linear.clauses===601&&input.linear.checks===625);
const cs=U.signature(s,"column_constraints").returnType;
for(const[path,want]of[[[1],"q i≤18"],[[2,2,2,2,1],"backCarry q L (i+1)≤1"],[[2,2,2,2,2,1],"10*carry q (i+1)≤q i+carry q i"],[[2,2,2,2,2,2,1],"q i+carry q i≤10*carry q (i+1)+9"],[[2,2,2,2,2,2,2,1],"10*backCarry q L i≤q i+backCarry q L (i+1)"],[[2,2,2,2,2,2,2,2],"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])ck("column projection "+path.join("."),T.compact(T.at(cs,path))===T.compact(want));
return JSON.stringify({schema:"p196-root370-nextports-scalar-repair-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_GIT_READBACK_PENDING",checks:checks.length,details:checks,source:input.files.source.pin,audit:input.files.audit.pin,arities:[25,23],new_Nat_helpers:[20,21],linear:input.linear,old_peer_reused:[620,16],prior_native_attempts:0,native:0,P196:"UNDECIDED"},null,2)+"\n";
}