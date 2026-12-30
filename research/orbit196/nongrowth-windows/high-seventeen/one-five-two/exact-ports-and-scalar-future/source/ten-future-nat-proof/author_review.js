function reviewTenScalarRepair(input){
const{H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();const checks=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" held whole identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
const old=input.files.original.raw,s=input.files.source.raw,a=input.files.audit.raw;
ck("literal imported full63 audit",a===input.files.original_audit.raw);
for(const[n,arity]of[["three_growing_ten_small_profiles",21],["reflected_fifteen_small_guard_impossible",27],["two_nongrowing_zero_zero_one_bound",15]]){const z=U.signature(s,n);ck(n+" literal interface",z.header===U.signature(old,n).header&&z.names.length===arity);ck(n+" complete audit application",a.includes(input.module+"."+n+" "+z.names.join(" ")));ck(n+" no public omega",!U.decl(s,n).includes("omega"));}
for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_ten_output"])ck("unchanged old private "+n,U.decl(old,n)===U.decl(s,n));
for(const[n,arity]of[["narrow_ten_normalize",5],["narrow_fifteen_normalize",5],["narrow_three_ten_profiles",20],["narrow_fifteen_small_values",25],["narrow_two_zero_one",16]]){const z=U.signature(s,n);ck(n+" full scalar arity",z.names.length===arity);ck(n+" no function hypotheses",!z.binderText.includes("→")&&!z.binderText.includes("carry"));ck(n+" warning-safe hypothesis labels",z.groups.filter(g=>!g.includes(": Nat")).every(g=>g.trim().startsWith("(_")));}
let restored=s.replace(input.scalars,"");for(const n of["three_growing_ten_small_profiles","reflected_fifteen_small_guard_impossible","two_nongrowing_zero_zero_one_bound"])restored=restored.replace(U.decl(restored,n),U.decl(old,n));ck("whole inverse exact",restored===old);
ck("Foundation-only import",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
ck("both literal residue guards retained",U.signature(s,"reflected_fifteen_small_guard_impossible").binderText.includes("s i%5≠2 ∧ s i%5≠3"));
ck("full15 no residue or guard premise",!(/Residue|Guard|%/.test(U.signature(s,"two_nongrowing_zero_zero_one_bound").binderText)));
ck("first room uses existing strict bound",s.includes("Nat.lt_trans hi (Nat.lt_succ_self N)")&&s.includes("Nat.lt_trans hAi (Nat.lt_succ_self (N+1))"));
for(const [h,n,r]of[["hSeven",7,2],["hEight",8,3]])ck("unchanged closed residue proof "+n,s.includes("(by simpa only ["+h+"] using (show "+n+" % 5 = "+r+" from by decide))"));
const oldOut=U.signature(s,"narrow_ten_output");ck("reused output helper full14",oldOut.names.length===14);
const newGrowth=U.decl(s,"narrow_three_ten_profiles");ck("two direct old output applications",(newGrowth.match(/:= narrow_ten_output/g)||[]).length===2);
ck("new linear177 counterexample clauses",input.linear.clauses===177&&input.linear.checks===180&&input.linear.implications===25);
const cs=U.signature(s,"column_constraints").returnType;
for(const[path,want]of[[[2,2,1],"carry q (i+1)≤1"],[[2,2,2,1],"backCarry q L i≤1"],[[2,2,2,2,1],"backCarry q L (i+1)≤1"],[[2,2,2,2,2,1],"10*carry q (i+1)≤q i+carry q i"],[[2,2,2,2,2,2,1],"q i+carry q i≤10*carry q (i+1)+9"],[[2,2,2,2,2,2,2,1],"10*backCarry q L i≤q i+backCarry q L (i+1)"],[[2,2,2,2,2,2,2,2],"q i+backCarry q L (i+1)≤10*backCarry q L i+9"]])ck("exact column projection "+path.join("."),T.compact(T.at(cs,path))===T.compact(want));
return JSON.stringify({schema:"p196-root370-ten-future-scalar-repair-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED_GIT_READBACK_PENDING",checks:checks.length,details:checks,source:input.files.source.pin,audit:input.files.audit.pin,arities:[21,27,15],new_private_scalar_arities:[5,5,20,25,16],old_private_declarations_literal:5,old_peer_reused:[1034,18],linear:input.linear,public_omega:0,native:0,P196:"UNDECIDED"},null,2)+"\n";
}