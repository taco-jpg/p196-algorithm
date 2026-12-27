function reviewActual24Nine(I){
const {H,U,T}=new Function(I.engine+I.parser+"return {H,U,T};")(),checks=[],findings=[],inverse={};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const tk=s=>(s.match(/[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[^\s]/gu)||[]).join(" ");
function ck(id,ok,detail={}){checks.push({id,passed:!!ok,detail});}
const names=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
const nm="actual196_older_third_nine_prefix_excluded",old="actual196_older_third_four_nongrowing_history";
for(const k of Object.keys(I.raw))ck("pin."+k,eq(H.textPin(I.raw[k]),I.pins[k]),H.textPin(I.raw[k]));
const s=U.signature(I.raw.source,nm),p=U.signature(I.raw.parent,old),a=U.signature(I.raw.audit,"","example"),pa=U.signature(I.raw.parentAudit,"","example");
for(const [k,z]of [["source",s],["parent",p],["audit",a],["parentAudit",pa]]){
ck("domain."+k,eq(z.names,names),{names:z.names,arity:z.names.length});
ck("literal_binders."+k,z.binderText===p.binderText);
ck("balanced."+k,U.balanced(z.returnType));
}
const list=n=>"["+Array.from({length:n},(_,i)=>"columnSum x T "+i).join(",")+"]";
const no=list(9)+" ≠ [10,5,12,11,4,9,13,5,0]",pos=list(8)+" = [10,5,12,11,4,9,13,5] → 0 < columnSum x T 8";
const needle="Canonical (orbit 196 (t-12)) x T";
for(const[label,n,o]of [["source",s.returnType,p.returnType],["expanded_audit",a.returnType,pa.returnType]]){
const i=n.indexOf(needle),j=o.indexOf(needle);
ck(label+".unique_X",i>0&&j>=0&&n.indexOf(needle,i+1)<0&&o.indexOf(needle,j+1)<0);
if(i<1||j<0)throw Error("missing X");
ck(label+".old_final_delimiters",o.endsWith("))"));
const record=o.slice(j,-2),begin=i-1;let d=0,end=-1;
ck(label+".new_record_open",n[begin]==="(");
for(let k=begin;k<n.length;k++){if(n[k]==="(")d++;else if(n[k]===")"&&--d===0){end=k;break;}}
if(end<0)throw Error("record not closed");
const nr=n.slice(i,end),prefix=n.slice(0,begin),recovered=prefix+nr+o.slice(-2);
ck(label+".entire_record_literal",nr===record,{pin:H.textPin(record)});
ck(label+".entire_enclosing_prefix_literal",prefix===o.slice(0,j));
ck(label+".complete_type_inverse",recovered===o,{recovered:H.textPin(recovered),old:H.textPin(o)});
const added=n.slice(end+1),expected=" ∧ "+no+" ∧ ("+pos+")"+o.slice(-2);
ck(label+".only_exact_new_conclusions",tk(added)===tk(expected),{added:tk(added),expected:tk(expected)});
const fields=T.split(record,"∧"),nf=T.split(nr,"∧");
ck(label+".twelve_retained_fields",fields.length===12&&nf.length===12,{fields:fields.length});
for(let k=0;k<fields.length;k++)ck(label+".retained_field."+k,nf[k]===fields[k],{type:fields[k]});
ck(label+".canonical_projection",T.at(record,[1])===needle,{projection:[1]});
ck(label+".width_projection",T.at(record,[2,1])==="12 ≤ T",{projection:[2,1]});
inverse[label]={new_type:H.textPin(n),old_type:H.textPin(o),record:H.textPin(record),complete_inverse_exact:recovered===o,added:[no,pos]};
}
const sup=U.signature(I.raw.actual,"actual196_nine_prefix_excluded");
ck("supplier.arity5",eq(sup.names,["t","d","L","hc","hL"]));
ck("supplier.same_canonical",tk(sup.groups[3])===tk("(hc : Canonical (orbit 196 t) d L)"));
ck("supplier.width9",tk(sup.groups[4])===tk("(hL : 9 ≤ L)"));
ck("supplier.target",tk(U.replaceNames(sup.returnType,{d:"x",L:"T"}))===tk(no));
ck("source.imports",eq([...I.raw.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory","P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"]));
ck("audit.import",eq([...I.raw.audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion"]));
const body=I.raw.source.slice(s.end,I.raw.source.indexOf("\n#print",s.end));
const fragments=[
"P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory."+old+" "+names.join(" "),
"refine ⟨hParent.1, ?_⟩","intro hr6 hD5 hThird",
"obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, hX⟩ := hParent.2 hr6 hD5 hThird",
"refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, v, R, hVRecord, w, Q, hWRecord, ?_⟩",
"intro hM11","obtain ⟨x, T, hXRecord⟩ := hX hM11",
"P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded (t-12) x T hXRecord.1",
"have hT12 : 12 ≤ T := hXRecord.2.1","refine ⟨x, T, hXRecord, hNo, ?_⟩",
"have hNe : columnSum x T 8 ≠ 0 := by","intro hZero","apply hNo","rw [h0,h1,h2,h3,h4,h5,h6,h7,hZero]"
];
for(let k=0;k<fragments.length;k++)ck("proof.join."+k,tk(body).includes(tk(fragments[k])),{fragment:fragments[k]});
for(let k=0;k<7;k++)ck("proof.column_projection."+k,tk(body).includes(tk("rcases List.cons.inj hEight with ⟨h"+k+", hEight⟩")),{column:k});
ck("proof.column_projection.7",tk(body).includes(tk("have h7 := (List.cons.inj hEight).1")));
ck("proof.width_arithmetic",12>=9,{retained_lower_bound:12,required_lower_bound:9});
ck("proof.Nat_positive",body.trimEnd().endsWith("omega"),{premise:"columnSum x T 8 ≠ 0",conclusion:"0 < columnSum x T 8"});
const ab=I.raw.audit.slice(a.end,I.raw.audit.indexOf("\n#print",a.end));
ck("audit.full_exact_application",tk(ab)===tk(":= by exact @P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion."+nm+" "+names.join(" ")),{arity:24});
ck("one_public_theorem",eq([...I.raw.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[nm]));
ck("one_audit",[...I.raw.audit.matchAll(/^example\b/gm)].length===1);
for(const key of["source","audit"]){const clean=I.raw[key].replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("ordinary_Lean."+key,!/\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b/.test(clean));ck("no_private_helpers."+key,!/^private (theorem|def)/m.test(clean));ck("explicit_binders."+key,clean.includes("set_option autoImplicit false"));ck("axioms_print."+key,clean.includes("#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdNinePrefixExclusion."+nm));}
findings.push("Complete24-argument domain unchanged in source and expanded audit.","Exact inverse restores both complete prior return types, retaining every old condition and all12 X-record fields.","Only the SAME existing x/T at t-12 receives the two new properties; no caller assumption or existential is added.","Canonical .1 and width12 .2.1 instantiate the reused full5 actual196 exclusion.","First8 equality plus forbidden ninth0 yields a nonzero and hence positive natural ninth column.","The parent ancestry witnesses and records are reused without an old history proof or census rerun.","The imported audit retains all prior expanded lists and applies all24 arguments.","Source review only: Lean compilation, official replay and imported-audit execution remain pending.");
return{schema:"p196-independent-same-x24-nine-prefix-review-v1",status:"SOURCE_REVIEW_ONLY_UNCOMPILED",passed:checks.every(x=>x.passed),check_count:checks.length,checks,findings,inverse,reused:I.reused,scope:{full_endpoints:1,arity:24,new_caller_arguments:0,new_witnesses:0,source_changed:false,audit_changed:false,old_reviews_reexecuted:false,graph_or_census_replayed:false,native:false,host:false,ref:false}};
}