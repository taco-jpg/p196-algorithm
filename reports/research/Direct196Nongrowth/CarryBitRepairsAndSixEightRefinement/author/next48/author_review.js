function review(input){
const{H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")();const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
for(const key of["original","source","audit","observed_failure"]){U.exactPin(input[key].raw,input[key].pin,key);ck(key+" whole bytes",true);}
const s=input.source.raw,old=input.original.raw;
ck("one exact body replacement",old.split(input.before).length===2&&s.split(input.after).length===2);
ck("whole source inverse exact",s.replace(input.after,input.before)===old);
for(const[name,arity]of [["ten_zero_nine_ten_ports",25],["low_one_three_high_small_profiles",23]]){const sig=U.signature(s,name);ck(name+" unchanged public declaration",U.decl(s,name)===U.decl(old,name)&&sig.names.length===arity);ck(name+" full audit call",input.audit.raw.includes(input.module+"."+name+" "+sig.names.join(" ")));}
for(const match of old.matchAll(/private theorem (\w+)/g)){const name=match[1];if(name==="narrow_high_small_profiles")ck("changed helper literal full21 header",U.signature(s,name).header===U.signature(old,name).header);else ck("other private body literal "+name,U.decl(s,name)===U.decl(old,name));}
const sig=U.signature(s,"narrow_high_small_profiles");ck("four Nat carry variables",["kn","jn","cn","bn"].every(v=>sig.names.includes(v)));
for(const[v,p]of [["kn","_hK"],["jn","_hJ"],["cn","_hC"],["bn","_hB"]]){const group=sig.groups.find(x=>x.includes("("+p+" :"));ck(v+" bound has explicit forward equation",group.includes("10*"+v+"≤"));ck(v+" explicit0/1 split",input.after.includes(v+"=0 ∨ "+v+"=1"));ck(v+" upper coefficient bound exists",v==="kn"?group.includes("k≤9"):group.includes((v==="jn"?"j":v==="cn"?"c":"b")+"≤18"));}
ck("all16 carry assignments represented",input.after.split("rcases h").length===6&&["hKnBits","hJnBits","hCnBits","hBnBits"].every(n=>input.after.includes("rcases "+n+" with")));
ck("original k-family proof retained per assignment",input.after.endsWith(input.before.split("\n").map(x=>"  "+x).join("\n")));
const actual=JSON.parse(input.observed_failure.raw);ck("exact rejected predecessor",actual.source.git_blob===input.original.pin.git_blob);ck("native debit retained",actual.active_seconds===input.resource_scope.charged_active_before&&actual.cleanup_seconds===input.resource_scope.charged_cleanup_before);ck("named observed diagnostic",actual.results[0].stdout.includes(":75:45: error: omega"));
ck("strict checks remain enabled",!s.includes("unnecessarySimpa false")&&!s.includes("warningAsError false"));ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
return{schema:"p196-nextports-explicit-carry-native-repair-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,details:checks,source:input.source.pin,audit:input.audit.pin,arities:[25,23],old_review_reused:[1395,18],four_carry_partitions:16,other_proof_changes:0,resource_scope:input.resource_scope,native:0,P196:"UNDECIDED"};
}