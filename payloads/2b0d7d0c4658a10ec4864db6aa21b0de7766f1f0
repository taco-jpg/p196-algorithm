function reviewProofOrganization(input){
const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" whole identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
const old=input.files.original.raw,s=input.files.source.raw,a=input.files.audit.raw;
const name="three_growing_two_small_nine_ten",oldSig=U.signature(old,name),newSig=U.signature(s,name);
ck("full22 literal header",oldSig.header===newSig.header&&newSig.names.length===22);
ck("audit literal",a===input.files.original_audit.raw);
for(const n of["back_bit","growing_balance","column_constraints","narrow_e_back","narrow_a_match","narrow_two_seven_rows"])ck("unchanged established declaration "+n,U.decl(old,n)===U.decl(s,n));
ck("four new helpers exactly",["narrow_index_room","narrow_e_normalized","narrow_seven_lower","narrow_e_values"].every(n=>s.includes("private theorem "+n)));
for(const[n,ar]of[["narrow_index_room",3],["narrow_e_normalized",5],["narrow_seven_lower",6],["narrow_e_values",4]]){const z=U.signature(s,n);ck(n+" arity",z.names.length===ar);ck(n+" Nat-only variable context",!z.binderText.includes("→"));ck(n+" small omega body",U.decl(s,n).includes("omega"));}
const pub=U.decl(s,name);ck("public body has no broad arithmetic tactic",!pub.includes("omega"));
ck("two exact low projections per F/A",["hACol.2.2.2.2.2.1","hACol.2.2.2.2.2.2.1","hFCol.2.2.2.2.2.1","hFCol.2.2.2.2.2.2.1"].every(x=>pub.includes("using "+x)));
ck("explicit E raw equation",pub.includes("d i+10*(carry e (i+1)+1)=e i+16+1+backCarry e (N+2) i"));
ck("three row conclusion unchanged",newSig.returnType===oldSig.returnType);
ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s)));
ck("Foundation-only imports",s.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
const oldInput=JSON.parse(input.files.original_input.raw),newInput=JSON.parse(input.files.build_input.raw);
const z=oldInput.endpoints[0].declaration,at=z.indexOf("theorem "+name),b=z.indexOf(" := by",at);
const newDecl=newInput.endpoints[0].declaration;
const restored=newDecl.replace(input.helpers,"").replace(input.body,z.slice(b+4));
ck("whole declaration inverse exact",restored===z);
const fail=JSON.parse(input.files.failed_native.raw);
ck("original failed native bound",fail.source.git_blob===input.files.original.pin.git_blob&&fail.results[0].status==="FAILED"&&fail.results[0].limit_reason==="MODULE_ACTIVE_LIMIT");
ck("original logs empty so no invented stall line",fail.results[0].stdout===""&&fail.results[0].stderr==="");
const cs=U.signature(s,"column_constraints").returnType;
ck("low lower projection exact",T.compact(T.at(cs,[2,2,2,2,2,1]))===T.compact("10*carry q (i+1)≤q i+carry q i"));
ck("low upper projection exact",T.compact(T.at(cs,[2,2,2,2,2,2,1]))===T.compact("q i+carry q i≤10*carry q (i+1)+9"));
return JSON.stringify({schema:"p196-root370-growing22-proof-organization-author-v1",status:"SOURCE_ONLY_REPAIR_NATIVE_PENDING",checks:checks.length,details:checks,source:input.files.source.pin,audit:input.files.audit.pin,original:input.files.original.pin,full_arguments:22,unchanged_private_declarations:6,new_Nat_helpers:4,public_body_omega:0,old_peer_scope_reused:[738,18],old_linear_scope_reused:{implications:9,clauses:443},failed_scope:{active_seconds:fail.active_seconds,cleanup_seconds:fail.cleanup_seconds,stalled_declaration:"UNKNOWN",unchanged_retry:false},native:0,P196:"UNDECIDED"},null,2)+"\n";
}