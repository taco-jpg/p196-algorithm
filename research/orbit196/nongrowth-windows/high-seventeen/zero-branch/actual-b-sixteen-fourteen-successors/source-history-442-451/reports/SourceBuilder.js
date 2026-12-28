function buildActualQ14ThreeSuccessors436(input) {
  const decl=Function(input.declaration_parser+";return declaration;")();
  function unwrap(s){s=s.trim();while(s.startsWith("(")&&s.endsWith(")")){let d=0,whole=true;for(let k=0;k<s.length;k++){if(s[k]==="(")d++;else if(s[k]===")")d--;if(d===0&&k<s.length-1){whole=false;break;}}if(!whole||d)break;s=s.slice(1,-1).trim();}return s;}
  function split(s,t){s=unwrap(s);let d=0,start=0,out=[];for(let k=0;k<s.length;k++){if("([{".includes(s[k]))d++;else if(")]}".includes(s[k]))d--;if(d===0&&s.startsWith(t,k)){out.push(s.slice(start,k).trim());start=k+t.length;k+=t.length-1;}}out.push(s.slice(start).trim());return out;}
  const sub=s=>s.replace(/\b(?:f|L|i)\b/g,x=>({f:"ff",L:"W",i:"10"}[x]));
  function role(body){const module=body.match(/^namespace (.+)$/m)[1],names=Array.from(body.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)).map(x=>x[1]);if(names.length!==1)throw Error("Nonunique public endpoint");return {body,module,endpoint:names[0],parsed:decl(body,names[0])};}
  const actual=role(input.actual_source),d14=role(input.dh14_source),d15=role(input.dh15_source),d16=role(input.dh16_source);
  const interfaces={};
  for(const [key,item] of [["dh14",d14],["dh16",d16]]){
    const full=split(item.parsed.result,"∧"),condition=split(full[1],"→"),fields=split(condition[1],"∧"),guard=split(fields[fields.length-1],"→");
    if(full.length!==2||condition.length!==2||guard.length!==2)throw Error("Unexpected conditional shape "+key);
    interfaces[key]={module:item.module,endpoint:item.endpoint,antecedent:condition[0],payload:condition[1],guard:guard[0],guarded:guard[1],field_count:fields.length,guard_projection:".2".repeat(fields.length-1),original_args:item.parsed.args};
  }
  {
    const full=split(d15.parsed.result,"∧"),condition=split(full[1],"→"),base=split(full[0],"∧"),oldCondition=split(base[1],"→");
    if(full.length!==2||condition.length!==3||oldCondition.length!==2)throw Error("Unexpected DH15 stronger shape");
    interfaces.dh15={module:d15.module,endpoint:d15.endpoint,antecedent:condition[0],payload:oldCondition[1],guard:condition[1],guarded:condition[2],base_condition_path:".1.2",guarded_path:".2",original_args:d15.parsed.args};
  }
  const marker="q 11=11 → d 13=16 → q 13=14 →\n    ";
  const at=actual.parsed.result.indexOf(marker);
  if(at<0||actual.parsed.result.indexOf(marker,at+1)>=0)throw Error("Parent conditional separator");
  const outer=actual.parsed.result.slice(0,at+marker.length),parentResult=actual.parsed.result.slice(at+marker.length);
  const helperStart=actual.body.indexOf("private theorem scalar_actual_zero_room");
  const helperEnd=actual.body.indexOf("private theorem scalar_q14_guard_values");
  const helpers=actual.body.slice(helperStart,helperEnd).trimEnd()+"\n";
  const proof=actual.parsed.proof,rawAt=proof.indexOf("  have hRaw :=\n");
  const frame=proof.slice(0,rawAt);
  const argsAt=proof.indexOf("      ff a e d W 10",rawAt),argsEnd=proof.indexOf("\n  have hResult := hRaw.1",argsAt);
  const rawArguments=proof.slice(argsAt,argsEnd);
  const guardAt=proof.indexOf("  rcases scalar_actual_guards_fourteen_fifteen"),guardEnd=proof.indexOf("\n  have hProjection := hResult",guardAt);
  const guardBlock=proof.slice(guardAt,guardEnd);
  if(rawAt<0||argsAt<0||argsEnd<0||guardAt<0||guardEnd<0)throw Error("Exact frame boundary missing");
  const module="P196.Direct196Nongrowth.HighSeventeenZeroActualBSixteenFourteenSuccessors";
  const endpoint="actual_high_seventeen_zero_b_sixteen_fourteen_successors";
  const guardActual="_root_.Direct196Nongrowth.DoubleLowGuard (s 14)\n      (carry s 14+backCarry s (N+1) 15)\n      (carry v 14+backCarry v (N+1) 15)";
  const branch=key=>"("+sub(interfaces[key].antecedent)+" →\n      ("+sub(interfaces[key].payload)+") ∧\n      ("+sub(interfaces[key].guarded)+"))";
  const tail="("+parentResult+") ∧\n    "+guardActual+" ∧\n    "+branch("dh14")+" ∧\n    "+branch("dh15")+" ∧\n    "+branch("dh16");
  const result=outer+tail;
  const inheritedOptions=actual.body.slice(actual.body.indexOf("set_option autoImplicit"),actual.body.indexOf("namespace "+actual.module));
  const comment="/-!\nSOURCE_ONLY_UNCOMPILED. Original13 and the entire no-four result are literal.\nThe SAME actual frame supplies guard14 internally. Complete DH14, DH15 and DH16\nconditional ports are retained, followed by their guard14 consequences.\nDH15 uses the stronger following-column supplier112b, not an intermediate wrapper.\nNo caller guard, room, row selector or width premise is added. Both F phases and\nall free reflected bits remain. The stronger DH15 author/peer packet was pending\nwhen this first complete pair was constructed; no native acceptance is claimed.\n-/\n";
  const imports=[actual.module,d14.module,d15.module,d16.module].map(x=>"import "+x).join("\n");
  const oldCall="  have hOld :=\n    "+actual.module+"."+actual.endpoint+"\n      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11\n      hQEleven hDSixteen hQFourteen\n";
  const rawCall=(key,item)=>"  have "+key+" :=\n    "+item.module+"."+item.endpoint+"\n"+rawArguments+"\n";
  const proofTail=oldCall+guardBlock+"\n"+rawCall("hFourteen",d14)+rawCall("hFifteen",d15)+rawCall("hSixteen",d16)+
    "  refine ⟨hOld,hGuard14,?_,?_,?_⟩\n"+
    "  · intro hDH14\n    have hPorts := hFourteen.2 hDH14\n    exact ⟨hPorts,hPorts"+interfaces.dh14.guard_projection+" hGuard14⟩\n"+
    "  · intro hDH15\n    exact ⟨hFifteen.1.2 hDH15,hFifteen.2 hDH15 hGuard14⟩\n"+
    "  · intro hDH16\n    have hPorts := hSixteen.2 hDH16\n    exact ⟨hPorts,hPorts"+interfaces.dh16.guard_projection+" hGuard14⟩\n";
  const source=imports+"\n\n"+comment+inheritedOptions+"namespace "+module+"\n\n"+helpers+"\n"+
    "theorem "+endpoint+"\n    "+actual.parsed.header+" :\n    "+result+" := by\n  "+frame+proofTail+
    "\n#print axioms "+module+"."+endpoint+"\n\nend "+module+"\n";
  const auditName="audit_"+endpoint;
  const audit="import "+module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    "theorem "+auditName+"\n    "+actual.parsed.header+" :\n    "+result+" := by\n"+
    "  intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQFourteen\n"+
    "  exact "+module+"."+endpoint+"\n    t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11\n    hQEleven hDSixteen hQFourteen\n\n"+
    "#print axioms "+auditName+"\n";
  return {module,endpoint,audit_name:auditName,source,audit,original_header:actual.parsed.header,literal_outer:outer,whole_parent_result:parentResult,complete_tail:tail,complete_result:result,copied_helper_block:helpers,copied_helper_names:["scalar_actual_zero_room","scalar_guard_sixteen","scalar_guard_low_one","scalar_actual_guard_thirteen","scalar_actual_guards_fourteen_fifteen","scalar_nine_ten_eleven_low"],literal_common_frame:frame,literal_raw60_arguments:rawArguments,literal_guard14_block:guardBlock,interfaces,raw_calls:{dh14:rawCall("hFourteen",d14),dh15:rawCall("hFifteen",d15),dh16:rawCall("hSixteen",d16)},old_actual_call:oldCall,proof_tail:proofTail,token_substitution:{f:"ff",L:"W",i:"10"},original_caller_arity:13,fully_applied_audit_arity:16,new_caller_hypotheses:[],new_helpers:0,public_solver_calls:0};
}