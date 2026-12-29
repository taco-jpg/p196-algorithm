function focusedG10FourteenReview(original, selectedAudit, repair, hash) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const lambdaApps=function lambdaApps(s,name,n,binders,body){let out="",pos=0;for(;;){let i=s.indexOf(name,pos);if(i<0)return out+s.slice(pos);out+=s.slice(pos,i);let at=i+name.length,args=[];for(let j=0;j<n;j++){while(/\s/.test(s[at]))at++;const start=at;if(s[at]==="("){let depth=0;do{if(s[at]==="(")depth++;if(s[at]===")")depth--;at++;}while(depth>0&&at<s.length);}else while(at<s.length&&/[A-Za-z0-9_'.]/.test(s[at]))at++;if(start===at)throw Error("missing argument");args.push(s.slice(start,at));}out+="((fun "+binders+" =>\n  "+body+") "+args.join(" ")+")";pos=at;}};
const norm = s => s.replace(/\s+/g, "");
const checks = [], ck = (name, pass, detail) => checks.push({name,pass:!!pass,detail});
const b=original.bodies, fd=def(b.ranges,"TenElevenFifthResult"), ra=examples(b.rawAudit);
const rn=["physical_ten_fourteen_fifth_ports","physical_ten_fourteen_sixth_nines"];
for(let i=0;i<2;i++){
 const h=split(header(b.raw,rn[i])), a=split(ra[i+4]);
 const p=lambdaApps(h.params,"TenElevenFifthResult",4,"(u : Nat → Nat) (L g3 g4 : Nat)",fd);
 const r=lambdaApps(h.result,"TenElevenFifthResult",4,"(u : Nat → Nat) (L g3 g4 : Nat)",fd);
 ck("complete_expanded_"+rn[i], norm(p)===norm(a.params)&&norm(r)===norm(a.result),
  {input_predicate_expanded:true,result_predicate_expanded:true,normalization:"whitespace only; every parenthesis and connective preserved"});
}
const line="open DecimalDigits FoldedDecimal NormalizationBridge\n";
const anchor="open P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction\n";
ck("exact_selected_audit_identity",hash(selectedAudit).git_blob==="1eca2ecb166f01bde8230b6aee855f57e0e113a4",hash(selectedAudit));
ck("sole_53_byte_insertion",selectedAudit===b.terminalAudit.replace(anchor,line+anchor)&&hash(selectedAudit).bytes-hash(b.terminalAudit).bytes===53,{inserted_line:line,original:"458f098ac4ac5a3fef5c9771caa0c04f2b260708"});
ck("exact_inverse",selectedAudit.replace(line,"")===b.terminalAudit,"Removing the unique namespace line recovers the exact original audit.");
ck("all_three_full_expected_types_literal",JSON.stringify(examples(selectedAudit))===JSON.stringify(examples(b.terminalAudit)),"Three complete example headers/results unchanged.");
const first="\nexample", tail="#print axioms";
ck("all_three_proofs_and_axiom_commands_literal",selectedAudit.slice(selectedAudit.indexOf(first))===b.terminalAudit.slice(b.terminalAudit.indexOf(first))&&selectedAudit.slice(selectedAudit.indexOf(tail))===b.terminalAudit.slice(b.terminalAudit.indexOf(tail)),"The whole audit suffix beginning at its first example is identical.");
ck("imports_options_unchanged",selectedAudit.replace(line,"").slice(0,selectedAudit.replace(line,"").indexOf(first))===b.terminalAudit.slice(0,b.terminalAudit.indexOf(first)),"Only the added open command changes the audit prefix.");
ck("all_sources_other_audits_identity_unchanged",["raw","terminal","actual","rawAudit","actualAudit"].every(k=>hash(b[k]).git_blob===(original.pins[k].git_blob||original.pins[k].computed_git_blob)),"All three source bodies and the other two full audits remain exact.");
ck("scope_defect_resolved",/^open DecimalDigits FoldedDecimal NormalizationBridge$/m.test(selectedAudit),"carry is in DecimalDigits; Admissible and nextColumns are in FoldedDecimal. No reliance on opens in an imported source.");
ck("repair_record_bindings",repair.original_audit.computed_git_blob===hash(b.terminalAudit).git_blob&&repair.selected_audit.git_blob===hash(selectedAudit).git_blob&&repair.inserted_line===line,"Independent comparison agrees with the exact author repair record.");
return {schema:"p196.g10-fourteen-independent-focused-comparison.v1",status:"CORRECTED_SELECTION_SOURCE_API_REVIEW",original_first:"2af718a3cbc96ae375aa30b524f5771a26454c6f",original_first_pass:50,original_first_total:53,checks,pass:checks.filter(x=>x.pass).length,total:checks.length,history:{two_observer_failures:"Original comparator expanded the physical result but incorrectly expected its hP input to remain named. Both complete input and result are expanded in the existing full audits; the corrected observer changes no candidate.",one_actual_static_defect:"Original terminal audit omitted defining namespace opens. The author added the exact53-byte line; the original audit and original failed comparison remain immutable.",native_failure_claimed:false},native_calls:0,lean_parser_calls:0,enumeration_calls:0,source_edits:0};
}
